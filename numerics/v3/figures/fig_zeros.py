r"""
fig_zeros.py -- Figure fig:zeros of arXiv:2608.12191 v3 (Section
subsec:det-wallmap): the zeros of D(a) = D(a, 0) on the symmetric slice
b = 0, in the complex a-plane.

Data (numerical, not recomputed here): ../out/n1_zeros.csv, written by
../n1_zeros.py.  Columns: n, Re/Im of the resonance zero a_n, Re/Im of
the independently located reflected zero a'_n ~ omega^{-1} conj(a_n),
omega = e^{2 pi i/5}, and mu_n - 1/2.  The file has n = 0..79; the figure
shows n = 0..78, i.e. the 158 zeros inside the last count circle
|a| = rho_78 ~ 148.4 (beta rho_n^{5/4} = 2 pi (n + 1), beta = B(3/4, 3/2)),
which is the range of the exact count in the text.  a_79 (|a_79| = 149.13)
lies outside that circle and is not drawn.

Drawn, with the definitions taken from main.tex:
  * the rays arg a = pi (resonance family) and arg a = 3 pi/5 (the wall
    carrying the reflected family), subsec:det-wallmap;
  * the ray arg a = pi/5, the Stokes ray of log D, eq:det-singlecycle and
    eq:det-twoterm (Section subsec:det-numerics);
  * Nishitani's sectors S_1 = {pi <= arg a <= 19 pi/15} and
    S_2 = {pi/3 <= arg a <= 3 pi/5} [Nis, Prop. 3.1], quoted in
    subsec:det-wallmap; the label map is
    C_0(a, 0) = D(a)/W[y_1, y_2].
Panel (a): the whole range |a| < 148.4; panel (b): |a| <~ 22, where single
zeros are resolved.

Usage:  python fig_zeros.py            writes ../../../../fig-zeros.pdf
        python fig_zeros.py --check    prints the plotted key values only
Requires numpy, matplotlib (tested 3.11.2) and a LaTeX installation
(text.usetex, Computer Modern).
"""
import argparse
import os

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
CSV = os.path.join(HERE, "..", "out", "n1_zeros.csv")
OUT = os.path.normpath(os.path.join(HERE, "..", "..", "..", "..", "fig-zeros.pdf"))

BETA = 0.95851218784  # B(3/4, 3/2) = Gamma(3/4)Gamma(3/2)/Gamma(9/4); --check
N_MAX = 78           # last count circle rho_78
OMEGA = np.exp(2j * np.pi / 5)
TOL = 1e-13         # arg tolerance: Im a_n for n >= 5 is at the 1e-14 floor

RAYS = {"res": np.pi, "wall": 3 * np.pi / 5, "stokes": np.pi / 5}
S1 = (np.pi, 19 * np.pi / 15)
S2 = (np.pi / 3, 3 * np.pi / 5)

# colour-blind-safe slots 1 and 2 of the reference palette (blue, orange);
# the two families also differ in marker shape and fill.
C_RES = "#257de0"
C_REF = "#f47230"
C_REF_EDGE = "#c4501a"
C_RAY = "#4d4d4d"
C_SECT = "#e4e4e4"
C_TEXT = "#191919"


def rho(n):
    return (2 * np.pi * (n + 1) / BETA) ** 0.8


def load():
    d = np.loadtxt(CSV, delimiter=",", skiprows=1)
    n = d[:, 0].astype(int)
    res = d[:, 1] + 1j * d[:, 2]
    ref = d[:, 3] + 1j * d[:, 4]
    keep = n <= N_MAX
    return n[keep], res[keep], ref[keep], (n, res, ref)


def check():
    from scipy.special import beta as B
    n, res, ref, (n_all, res_all, _) = load()
    print(f"beta = B(3/4,3/2) = {B(0.75, 1.5):.10f} (script constant {BETA})")
    print(f"rows in CSV: {len(n_all)} (n = {n_all.min()}..{n_all.max()}); "
          f"plotted: n = 0..{n.max()} -> {len(res)} + {len(ref)} = "
          f"{len(res) + len(ref)} zeros")
    print(f"count circle rho_78 = {rho(N_MAX):.4f}; "
          f"max |a_n| plotted = {abs(res).max():.4f}, max |a'_n| = "
          f"{abs(ref).max():.4f}; |a_79| = {abs(res_all[-1]):.4f} (not drawn)")
    inside = np.all(abs(res) < rho(N_MAX)) and np.all(abs(ref) < rho(N_MAX))
    print(f"all plotted zeros inside rho_78: {inside}")
    refl = np.max(abs(ref - np.conj(res) / OMEGA))
    print(f"max |a'_n - omega^-1 conj(a_n)| = {refl:.2e} "
          "(limited by the CSV rounding of Im a_n to 4 digits)")
    arg_res = np.mod(np.angle(res), 2 * np.pi)
    arg_ref = np.angle(ref)
    print(f"resonance: arg a_n - pi in [{(arg_res - np.pi).min():.2e}, "
          f"{(arg_res - np.pi).max():.2e}]  (inside S_1 = [pi, 19pi/15]: "
          f"{np.all((arg_res >= S1[0] - TOL) & (arg_res <= S1[1]))})")
    print(f"reflected: 3pi/5 - arg in [{(3*np.pi/5 - arg_ref).min():.2e}, "
          f"{(3*np.pi/5 - arg_ref).max():.2e}]  (inside S_2 = [pi/3, 3pi/5]: "
          f"{np.all((arg_ref >= S2[0]) & (arg_ref <= S2[1] + TOL))})")
    print("rays drawn (arg/pi): pi -> 1, wall 3pi/5 -> 0.6, Stokes pi/5 -> 0.2")
    print(f"sectors drawn (arg/pi): S_1 [1, {19/15:.4f}], S_2 [{1/3:.4f}, 0.6]")
    print("panel (b) zeros (|a| < 22):")
    for k in range(len(n)):
        if abs(res[k]) < 22:
            print(f"  n={n[k]}: a_n = {res[k].real:+.5f} {res[k].imag:+.2e}i"
                  f"   a'_n = {ref[k].real:+.5f} {ref[k].imag:+.5f}i"
                  f"   |a_n| = {abs(res[k]):.5f}")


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


def draw_panel(ax, n, res, ref, R, lim, ms, label_rays, zoom_box=None,
               circle=False, nlabels=False):
    from matplotlib.patches import Wedge, Rectangle, Circle
    for (a0, a1), name in ((S1, r"$S_1$"), (S2, r"$S_2$")):
        ax.add_patch(Wedge((0, 0), R, np.degrees(a0), np.degrees(a1),
                           facecolor=C_SECT, edgecolor="none", zorder=0))
    for key, ang in RAYS.items():
        ls = (0, (4, 2.5)) if key == "stokes" else "-"
        ax.plot([0, R * np.cos(ang)], [0, R * np.sin(ang)], color=C_RAY,
                lw=0.7, ls=ls, zorder=1)
    if circle:
        r78 = rho(N_MAX)
        ax.add_patch(Circle((0, 0), r78, fill=False, ec="#8c8c8c", lw=0.5,
                            ls=(0, (1, 1.5)), zorder=1))
    ax.axhline(0, color="#b0b0b0", lw=0.4, zorder=0.5)
    ax.axvline(0, color="#b0b0b0", lw=0.4, zorder=0.5)
    ax.plot(res.real, res.imag, ls="none", marker="o", ms=ms, mfc=C_RES,
            mec="white", mew=0.3, zorder=3, label=r"$a_n$ (resonance)")
    ax.plot(ref.real, ref.imag, ls="none", marker="^", ms=ms * 1.1,
            mfc="white", mec=C_REF_EDGE, mew=0.4 if ms < 3 else 0.7, zorder=3,
            label=r"$\omega^{-1}\bar a_n$ (reflected)")
    if zoom_box is not None:
        (x0, x1), (y0, y1) = zoom_box
        ax.add_patch(Rectangle((x0, y0), x1 - x0, y1 - y0, fill=False,
                               ec=C_TEXT, lw=0.6, zorder=4))
        ax.text(x1 + 3, y1 + 2, r"(b)", fontsize=8, va="bottom", ha="left")
    ax.set_xlim(*lim[0])
    ax.set_ylim(*lim[1])
    ax.set_aspect("equal")
    ax.set_xlabel(r"$\operatorname{Re} a$")
    ax.set_ylabel(r"$\operatorname{Im} a$", labelpad=1)
    for side in ("top", "right"):
        ax.spines[side].set_visible(False)
    return label_rays


def main():
    p = argparse.ArgumentParser(description=__doc__.splitlines()[1])
    p.add_argument("--check", action="store_true")
    p.add_argument("--out", default=OUT)
    a = p.parse_args()
    if a.check:
        check()
        return
    plt = setup_mpl()
    n, res, ref, _ = load()

    fig, (axa, axb) = plt.subplots(1, 2, figsize=(6.1, 3.05))
    fig.subplots_adjust(left=0.085, right=0.99, bottom=0.14, top=0.97,
                        wspace=0.28)

    # (a) full range
    lim_a = ((-165, 105), (-110, 160))
    box = ((-25, 12), (-12, 25))
    draw_panel(axa, n, res, ref, 240, lim_a, 1.6, True, zoom_box=box,
               circle=True)
    axa.set_xticks([-150, -100, -50, 0, 50, 100])
    axa.set_yticks([-100, -50, 0, 50, 100, 150])
    kw = dict(fontsize=8, color=C_TEXT)
    axa.text(-160, 6, r"$\arg a=\pi$", ha="left", va="bottom", **kw)
    axa.text(-40, 152, r"$\arg a=\tfrac{3\pi}{5}$", ha="left", va="center",
             **kw)
    axa.text(101, 74, r"$\arg a=\tfrac{\pi}{5}$", ha="right", va="bottom",
             **kw)
    axa.text(101, 62, r"(Stokes ray of $\log D$)", ha="right", va="top",
             fontsize=7, color=C_TEXT)
    axa.text(-120, -62, r"$S_1$", ha="center", va="center", **kw)
    axa.text(20, 128, r"$S_2$", ha="center", va="center", **kw)
    axa.text(-160, 158, r"dotted circle:" "\n" r"$|a|=\rho_{78}\approx148.4$",
             ha="left", va="top", fontsize=7, color="#555555")
    axa.text(0.02, 0.0, r"(a)", transform=axa.transAxes, fontsize=8,
             va="bottom")
    axa.legend(loc="lower right", bbox_to_anchor=(1.0, 0.1), frameon=False,
               handletextpad=0.3, borderaxespad=0.2, markerscale=1.6)

    # (b) zoom
    lim_b = ((-25, 12), (-12, 25))
    draw_panel(axb, n, res, ref, 60, lim_b, 4.2, False)
    axb.set_xticks([-20, -10, 0, 10])
    axb.set_yticks([-10, 0, 10, 20])
    axb.text(-24.5, 0.8, r"$\pi$", ha="left", va="bottom", **kw)
    axb.text(-5.6, 24.2, r"$\tfrac{3\pi}{5}$", ha="left", va="center", **kw)
    axb.text(11.6, 7.4, r"$\tfrac{\pi}{5}$", ha="right", va="top", **kw)
    axb.text(-19, -8.5, r"$S_1$", ha="center", va="center", **kw)
    axb.text(1.5, 21, r"$S_2$", ha="center", va="center", **kw)
    for k in (0, 1, 2):
        z = res[k]
        axb.annotate(rf"$a_{k}$", (z.real, z.imag), (z.real, z.imag - 2.6),
                     ha="center", va="top", fontsize=7.5)
        w = ref[k]
        axb.annotate(rf"$\omega^{{-1}}\bar a_{k}$", (w.real, w.imag),
                     (w.real + 1.4, w.imag - 0.4), ha="left", va="center",
                     fontsize=7.5)
    axb.text(0.02, 0.0, r"(b)", transform=axb.transAxes, fontsize=8,
             va="bottom")

    fig.savefig(a.out)
    print("wrote", a.out)


if __name__ == "__main__":
    main()
