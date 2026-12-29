r"""
n3_validate.py -- cross-checks of the Stokes-multiplier normalisation used
in n3_tronquee.py (Sibuya normalisation restored from the five lines via the
parameter-independent adjacent Wronskians).
  (1) C_0(a, 0) from n3_tronquee (40 digits, Taylor lines) against
      D(a)/W[y_1, y_2] from dcore.py (double precision, the Sibuya-
      normalised numba solver), W[y_1, y_2] = 2 e^{-i pi/10};
  (2) the rotation identity C_k(a, b) = C_0(omega^{-2k} a, omega^{-3k} b),
      k = 1..4, at a generic complex (a, b) (it holds only if the
      normalisation is the Sibuya one up to the rotation constants);
  (3) C_0(0, 0) = 1 + omega (Sibuya, Thm 23.1).
Usage:  python n3_validate.py [--quick]   (--quick: skip (2))
Output: out/n3_validate.txt
"""
import os
import sys
import numpy as np
import mpmath as mp

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import dcore as dc            # noqa: E402
import n3_tronquee as n3      # noqa: E402

rep = []
for a in (3 + 2j, -4.0 + 1.0j, 0.5 - 7.0j):
    lg, e, h, ok = dc.logD_batch(np.array([a]))
    C0d = np.exp(lg[0])/(2*np.exp(-1j*np.pi/10))
    C, _, _ = n3.stokes_data(mp.mpc(a), mp.mpf(0))
    rep.append(f"(1) a = {a}: dcore {C0d:.12f}  n3 {complex(C[0]):.12f}  "
               f"|diff| = {abs(C0d - complex(C[0])):.1e}")
if "--quick" not in sys.argv:
    a, b = mp.mpc(-4.4, 0.3), mp.mpc(1.7, -0.2)
    C, _, _ = n3.stokes_data(a, b)
    for k in range(1, 5):
        Ck, _, _ = n3.stokes_data(a*n3.OMEGA**(-2*k), b*n3.OMEGA**(-3*k))
        rep.append(f"(2) k = {k}: |C_k(a,b) - C_0(w^-2k a, w^-3k b)| = "
                   f"{mp.nstr(abs(C[k] - Ck[0]), 3)}")
C, _, _ = n3.stokes_data(mp.mpf(0), mp.mpf(0))
rep.append(f"(3) |C_0(0,0) - (1 + omega)| = {mp.nstr(abs(C[0] - 1 - n3.OMEGA), 3)}")
print("\n".join(rep))
with open(os.path.join(HERE, 'out', 'n3_validate.txt'), 'w') as f:
    f.write("\n".join(rep) + "\n")
