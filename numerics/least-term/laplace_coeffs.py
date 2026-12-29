# SPDX-License-Identifier: BSD-3-Clause
r"""laplace_coeffs.py -- asymptotic expansion of V_M(x) = PV int_0^oo e^{-xt} t^M 2/(1-t^2) dt
for M = x + rho, x -> oo, rho bounded (Laplace's method at the pole t = 1, PV).

 T = PV int t^M e^{-xt}/(1-t) = -e^{-x} PV int_{-1}^oo e^{M log(1+y) - x y} dy/y
 U =    int t^M e^{-xt}/(1+t) =  e^{-x}    int_{-1}^oo e^{M log(1+y) - x y} dy/(2+y)
Scale y = z/sqrt(x), h = 1/sqrt(x).  Output: -(1/2pi) V_M e^{x} sqrt(2 pi x) = sum_j x^{-j} P_j(rho).
"""
import sympy as sp
z, h, rho = sp.symbols('z h rho', real=True)
ORD = 6   # powers of h kept
y = z*h
# exponent minus (-z^2/2):  x(log(1+y) - y) + rho log(1+y),  x = 1/h^2
ex = sp.series((sp.log(1+y) - y)/h**2 + z**2/2 + rho*sp.log(1+y), h, 0, ORD).removeO()
F = sp.series(sp.exp(ex), h, 0, ORD).removeO()
F = sp.expand(F)


def gauss(poly):
    """int_R e^{-z^2/2} poly(z) dz / sqrt(2 pi)."""
    poly = sp.Poly(sp.expand(poly), z)
    s = 0
    for (n,), cf in poly.terms():
        if n % 2 == 0:
            s += cf*sp.factorial2(n-1) if n > 0 else cf
    return sp.expand(s)


# T: -e^{-x} PV int F dz/z  -> only odd part of F contributes: int (F_odd/z)
Fz = sp.Poly(F, z)
odd = sum(cf*z**(n-1) for (n,), cf in Fz.terms() if n % 2 == 1)
T = -gauss(odd)                       # times sqrt(2pi) e^{-x}
# U: e^{-x} int F * h dz/(2 + z h)
G = sp.expand(sp.series(F*h/(2 + z*h), h, 0, ORD+1).removeO())
U = gauss(G)                          # times sqrt(2pi) e^{-x}
tot = sp.expand(-(T + U)/(2*sp.pi)*sp.sqrt(2*sp.pi))   # = -(1/2pi) V e^{x}
# multiply by sqrt(2 pi x) = sqrt(2pi)/h  -> divide by h, and sqrt(2pi): tot already has sqrt(2pi)^2/(2pi)=1
res = sp.expand(tot/h)
res = sp.collect(res, h)
for j in range(0, ORD-1, 2):
    print("x^-%d :" % (j//2), sp.factor(res.coeff(h, j)))
for j in range(1, ORD-1, 2):
    print("odd h^%d coefficient (should be 0):" % j, sp.simplify(res.coeff(h, j)))
