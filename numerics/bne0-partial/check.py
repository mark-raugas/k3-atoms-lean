# SPDX-License-Identifier: BSD-3-Clause
r"""check.py -- compare log D(a,b;hbar) with the single-cycle expansion off the slice.
(a,b) = (e^{i alpha}, e^{3i alpha/2} beta), hbar > 0.  Periods at (1, beta) by
continuation from the slice (roots 0, -i, i), scaled by a^{5/4 - 5k/2}.
Prints r_N = log D - kappa0 - sum_{k<N} hbar^{2k-1} Z_{2k}(gamma_-) for N = 1..4, and
the two-term ratio D/(e^{kappa0} e^{Z(gamma_-,hbar)}) - 1 against e^{Z(gamma_+,hbar)}."""
import sys
import mpmath as mp
from cubic import track, Dhb
mp.mp.dps = 30
BETA = mp.beta(0.75, 1.5)
k0 = mp.log(2) + 1j*mp.pi/10

def periods(beta, kmax=3):
    rm, Zm = track(0, 0, 0, 0, (0, 0, 0), steps=1) if False else (None, None)
    r0 = (mp.mpc(0), mp.mpc(0, -1), mp.mpc(0, 1))
    if beta == 0:
        from cubic import loop_periods
        Zm = loop_periods(1, 0, *r0, kmax=kmax, N=1600, ref=BETA*mp.exp(-3j*mp.pi/4))
        Zp = loop_periods(1, 0, r0[0], r0[2], r0[1], kmax=kmax, N=1600, ref=BETA*mp.exp(3j*mp.pi/4))
        return Zm, Zp
    _, Zm = track(1, 0, 1, beta, r0, steps=40, kmax=kmax, ref0=BETA*mp.exp(-3j*mp.pi/4))
    _, Zp = track(1, 0, 1, beta, (r0[0], r0[2], r0[1]), steps=40, kmax=kmax, ref0=BETA*mp.exp(3j*mp.pi/4))
    return Zm, Zp

def run(alpha_over_pi, beta, hbs):
    alpha = alpha_over_pi*mp.pi
    a = mp.exp(1j*alpha); b = mp.exp(1.5j*alpha)*beta
    Zm1, Zp1 = periods(beta)
    sc = lambda Z: [a**(mp.mpf(5)/4 - mp.mpf(5)*k/2)*Z[k] for k in range(len(Z))]
    Zm, Zp = sc(Zm1), sc(Zp1)
    print(f"\n(alpha, beta) = ({alpha_over_pi}pi, {mp.nstr(beta,4)});  a = {mp.nstr(a,6)}, b = {mp.nstr(b,6)}")
    print("  arg Z0(g+)/pi (continued) =", mp.nstr((5*alpha/4 + mp.arg(Zp1[0]) + (2*mp.pi if mp.arg(Zp1[0]) < 0 else 0))/mp.pi, 6),
          " Z0(g-) =", mp.nstr(Zm[0], 8), " Z2 =", mp.nstr(Zm[1], 8), " Z4 =", mp.nstr(Zm[2], 8), " Z6 =", mp.nstr(Zm[3], 8))
    for hb in hbs:
        hb = mp.mpf(hb)
        Dv = Dhb(a, b, hb)
        L = mp.log(Dv)
        base = L - k0 - Zm[0]/hb
        base -= 2j*mp.pi*mp.nint(mp.im(base)/(2*mp.pi))
        rs = [base]
        acc = base
        for k in range(1, 4):
            acc = acc - hb**(2*k-1)*Zm[k]; rs.append(acc)
        Zpq = sum(hb**(2*k-1)*Zp[k] for k in range(4))
        Zmq = sum(hb**(2*k-1)*Zm[k] for k in range(4))
        two = Dv/(mp.exp(k0 + Zmq)) - 1
        print(f"  hbar={mp.nstr(hb,3):5s} |r1|={mp.nstr(abs(rs[0]),3):9s} |r2|={mp.nstr(abs(rs[1]),3):9s} |r3|={mp.nstr(abs(rs[2]),3):9s} |r4|={mp.nstr(abs(rs[3]),3):9s}"
              f"  hb^7|Z8|~?  hb^5|Z6|={mp.nstr(hb**5*abs(Zm[3]),3):9s}  D/single-1={mp.nstr(two,5)}  e^Z(g+,hb)={mp.nstr(mp.exp(Zpq),5)}", flush=True)

pts = [(0, mp.mpf('0.2'), ['0.3', '0.2', '0.12']),
       (mp.mpf('0.3'), mp.mpf('0.15')*mp.exp(1j*mp.pi/3), ['0.3', '0.2', '0.12']),
       (mp.mpf('0.65'), mp.mpf('0.2'), ['0.12', '0.06', '0.04']),
       (mp.mpf('0.80'), mp.mpf('0.2'), ['0.12', '0.06']),
       (mp.mpf('0.65'), mp.mpf('0'), ['0.12', '0.06'])]
sel = sys.argv[1:] and [int(x) for x in sys.argv[1:]] or range(len(pts))
for i in sel:
    run(*pts[i])
