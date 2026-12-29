# SPDX-License-Identifier: BSD-3-Clause
r"""large_order.py -- checks on the Borel transform of sum K_{2k} u^{1-2k}.

Reads k2k.txt (k2k_series.py).  With s = e^{i pi/4} t, v = e^{-i pi/4} u:
  K_{2k} = -i c_k e^{-i pi (1-2k)/4},  c_k > 0  (eq:lg-Kreal),
  b(s) := e^{-i pi/4} Bhat(e^{-i pi/4} s) = -i c(s),  c(s) = sum_k c_k s^{2k-2}/(2k-2)!.
Predictions of DRAFT.tex (Theorem S3):
  (1) c_k > 0; radius of convergence beta; singularities of c only on s^2 >= beta^2 real;
  (2) c_k = (1/pi) sum_{j>=0} e_j beta^{j+1-2k} (2k-2-j)! + O((2 beta)^{-2k} (2k)!),
      where 1 + sum_j e_j v^{-j} = exp( sum_k (-1)^{k+1} c_k v^{1-2k} )   (Stokes constant 1).
"""
import mpmath as mp
mp.mp.dps = 60
rows = [l.split() for l in open('k2k.txt')]
K = {int(r[0]): mp.mpc(mp.mpf(r[1]), mp.mpf(r[2])) for r in rows}
KMAX = max(K)
beta = mp.beta(mp.mpf(3)/4, mp.mpf(3)/2)
c = {}
bad = 0
for k in range(1, KMAX+1):
    z = K[k]*mp.exp(mp.mpc(0, mp.pi*(1-2*k)/4))*mp.mpc(0, 1)   # should be c_k > 0
    if abs(z.imag) > mp.mpf(10)**(-45)*abs(z) or z.real <= 0: bad += 1
    c[k] = z.real
print("c_k real positive for all k <= %d: %s" % (KMAX, bad == 0))
# e_j
J = 40
ser = [mp.mpf(0)]*(J+1)       # exponent series in w = 1/v
for k in range(1, KMAX+1):
    if 2*k-1 <= J: ser[2*k-1] = (-1)**(k+1)*c[k]
e = [mp.mpf(1)] + [mp.mpf(0)]*J   # exp via n e_n = sum_{m=1}^n m a_m e_{n-m}
for n in range(1, J+1):
    e[n] = sum(m*ser[m]*e[n-m] for m in range(1, n+1))/n
print("e_1..e_4:", [mp.nstr(x, 12) for x in e[1:5]])
print("\n k   c_k*pi*beta^(2k-1)/(2k-2)!   rel.err of (2) with j<=J_opt   J_opt   (1/2)^(2k-1)")
for k in (2, 4, 8, 12, 16, 20, 30, 40, 50, 60, 70, 80):
    if k > KMAX: break
    m = 2*k-2
    lead = c[k]*mp.pi*beta**(2*k-1)/mp.factorial(m)
    best = None
    acc = mp.mpf(0)
    terms = []
    for j in range(0, min(J, m)+1):
        terms.append(e[j]*beta**(j+1-2*k)*mp.factorial(m-j)/mp.pi)
    # truncate at least term
    jmin = min(range(len(terms)), key=lambda j: abs(terms[j]))
    acc = sum(terms[:jmin+1])
    print("%3d   %s   %s   %3d   %s" % (k, mp.nstr(lead, 15), mp.nstr(abs(acc/c[k]-1), 3), jmin,
          mp.nstr(mp.mpf(2)**(-(2*k-1)), 3)))
# Pade in z = s^2
N = KMAX
a = [c[k+1]/mp.factorial(2*k) for k in range(N)]     # c(s) = sum a_k z^k
mp.mp.dps = 400
a = [mp.mpf(x) for x in a]
L = (N-1)//2
p, q = mp.pade(a[:2*L+1], L, L)
mp.mp.dps = 60
roots = mp.polyroots(q[::-1], maxsteps=2000, extraprec=2000)
roots = sorted(roots, key=abs)
print("\nPade [%d/%d] in z = s^2: poles (z/beta^2), smallest 12:" % (L, L))
for r in roots[:12]:
    print("   ", mp.nstr(r/beta**2, 12))
offaxis = [r for r in roots if abs(r.imag) > 1e-6*abs(r) or r.real < 0]
print("poles off the positive real z-axis: %d of %d;  smallest |z|/beta^2 among them: %s" %
      (len(offaxis), len(roots), mp.nstr(min([abs(r) for r in offaxis])/beta**2, 6) if offaxis else '-'))
