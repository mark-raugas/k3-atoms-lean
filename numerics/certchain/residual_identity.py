# SPDX-License-Identifier: BSD-3-Clause
# Copyright (c) 2026, Mark Raugas
r"""
residual_identity.py -- proof by exact polynomial arithmetic of the seed
identity x^12 r = F(u, t) of the evaluator (lem:ev-residual), without SymPy.

Setting.  Q = x^3 + a x, u = a/x^2, t = x^{-5},
    g2(u) = -(5u^2 + 6u + 21) / (32 (1+u)^3),
    g4(u) = -(1105u^4 + 5340u^3 + 9798u^2 + 924u + 13041) / (2048 (1+u)^6),
    delta = t g2(u) + t^2 g4(u),  P = sqrt(Q) (1 + delta),  l = P'/P,
    r = P^2 - Q - l'/2 + l^2/4.
With theta = x d/dx, which acts on functions of (u, t) as the derivation
-2u d/du - 5t d/dt (chain rule), one has x l = L and x^2 l' = theta L - L,
    L = (3 + u)/(2(1 + u)) + theta(delta)/(1 + delta),
so x^12 r = Fdef(u, t) with
    Fdef = t^{-3} (1 + u)(2 delta + delta^2) + t^{-2} (L^2/4 + L/2 - theta(L)/2).
This script computes Fdef in Q(u, t) with FLINT's exact multivariate
polynomials (fmpq_mpoly), reduces it, and checks
    Fdef = N(u, t) / (2^22 (1 + u)^11 H(u, t)^2),
    H = 2048 (1+u)^6 (1 + delta)    (a polynomial),
with N the integer polynomial stored in residual_data.json.  It also checks
    * F(0, 0) = 13844061/32768;
    * deg_t N = 5, deg_u N <= 21, and the t-expansion of N used by the evaluator;
    * (with --dcert) that ../cap/dcert.py's SymPy-derived data symbolic(4)
      (g_j, g_j', F numerator and factored denominator) equal these exactly;
    * (with --lean FILE) that the coefficient lists of the Lean module
      K3Atoms/DetEvalResidual.lean are these polynomials;
    * (always) the chain-rule step: at 12 rational points (x, a) the
      uncancelled definition of x^12 r, evaluated with exact second-order jets
      in x (Fractions only), equals N/Den.  This is a consistency check of the
      hand argument, not part of the proof.
Writes residual_data.json (--write) or verifies against it (default).

Usage:  python -I residual_identity.py [--write] [--dcert] [--lean FILE]
Exit status 0 iff every check passes.  Runtime < 1 s (plus SymPy with --dcert).
"""
import json
import os
import sys
from fractions import Fraction as Fr

from flint import fmpq, fmpq_mpoly_ctx

HERE = os.path.dirname(os.path.abspath(__file__))
DATA = os.path.join(HERE, 'residual_data.json')

ctx = fmpq_mpoly_ctx.get(('u', 't'), 'lex')
u, t = ctx.gens()
ONE = ctx.from_dict({(0, 0): 1})


def need(c, msg):
    if not c:
        raise SystemExit('CHECK FAILED: ' + msg)


# ---- rational functions as (num, den) pairs of fmpq_mpoly -------------------

def theta_poly(p):
    """theta = -2u d/du - 5t d/dt on a polynomial."""
    return -2*u*p.derivative('u') - 5*t*p.derivative('t')


class RF:
    def __init__(self, n, d=None):
        self.n, self.d = n, (ONE if d is None else d)
        need(not self.d.is_zero(), 'zero denominator')

    def __add__(self, o):
        o = o if isinstance(o, RF) else RF(ONE*o)
        return RF(self.n*o.d + o.n*self.d, self.d*o.d)

    __radd__ = __add__

    def __neg__(self):
        return RF(-self.n, self.d)

    def __sub__(self, o):
        return self + (-(o if isinstance(o, RF) else RF(ONE*o)))

    def __rsub__(self, o):
        return (-self) + o

    def __mul__(self, o):
        o = o if isinstance(o, RF) else RF(ONE*o)
        return RF(self.n*o.n, self.d*o.d)

    __rmul__ = __mul__

    def __truediv__(self, o):
        o = o if isinstance(o, RF) else RF(ONE*o)
        return RF(self.n*o.d, self.d*o.n)

    def theta(self):
        """theta is a derivation: theta(n/d) = (theta(n) d - n theta(d)) / d^2."""
        return RF(theta_poly(self.n)*self.d - self.n*theta_poly(self.d), self.d*self.d)


# ---- the data of the paper ---------------------------------------------------

G2N = [-21, -6, -5]                      # ascending in u
G2D = (32, 3)                            # 32 (1+u)^3
G4N = [-13041, -924, -9798, -5340, -1105]
G4D = (2048, 6)                          # 2048 (1+u)^6


def upoly(cs):
    return sum((c*u**i for i, c in enumerate(cs)), 0*ONE)


def residual():
    g2 = RF(upoly(G2N), G2D[0]*(1 + u)**G2D[1])
    g4 = RF(upoly(G4N), G4D[0]*(1 + u)**G4D[1])
    tt = RF(t)
    delta = tt*g2 + tt*tt*g4
    L = RF(3 + u, 2*(1 + u)) + delta.theta()/(1 + delta)
    F = (RF(1 + u)*(2*delta + delta*delta))/(tt*tt*tt) \
        + (L*L/4 + L/2 - L.theta()/2)/(tt*tt)
    H = 2048*(1 + u)**6 + t*64*(1 + u)**3*upoly(G2N) + t*t*upoly(G4N)
    X = (1 + delta)*RF(2048*(1 + u)**6)
    need(X.n == H*X.d, 'H = 2048 (1+u)^6 (1 + delta)')
    Den = 2**22*(1 + u)**11*H**2
    # N := F * Den must be a polynomial: N = F.n * Den / F.d exactly
    q, rem = divmod(F.n*Den, F.d)
    need(rem.is_zero(), 'F * Den is not a polynomial')
    return F, H, Den, q


def poly_to_lists(p):
    """N = sum_j t^j n_j(u): [[n_0 coeffs ascending], ...] as integer strings."""
    d = p.to_dict()
    dt = max(k[1] for k in d)
    out = []
    for j in range(dt + 1):
        du = max([k[0] for k in d if k[1] == j] + [0])
        out.append([str(d.get((i, j), 0)) for i in range(du + 1)])
    return out


def lists_to_poly(ls):
    p = 0*ONE
    for j, cs in enumerate(ls):
        for i, c in enumerate(cs):
            p += fmpq(int(c))*u**i*t**j
    return p


# ---- exact jets in x (chain-rule consistency check) --------------------------

class J2:
    """f, f', f'' at a point (exact Fractions)."""
    def __init__(self, a, b=0, c=0):
        self.v = (Fr(a), Fr(b), Fr(c))

    def __add__(self, o):
        o = o if isinstance(o, J2) else J2(o)
        return J2(*(x + y for x, y in zip(self.v, o.v)))

    __radd__ = __add__

    def __sub__(self, o):
        o = o if isinstance(o, J2) else J2(o)
        return J2(*(x - y for x, y in zip(self.v, o.v)))

    def __rsub__(self, o):
        return J2(o) - self

    def __mul__(self, o):
        o = o if isinstance(o, J2) else J2(o)
        a, b, c = self.v
        d, e, f = o.v
        return J2(a*d, a*e + b*d, a*f + 2*b*e + c*d)

    __rmul__ = __mul__

    def inv(self):
        a, b, c = self.v
        return J2(1/a, -b/a**2, 2*b*b/a**3 - c/a**2)

    def __truediv__(self, o):
        o = o if isinstance(o, J2) else J2(o)
        return self*o.inv()

    def __rtruediv__(self, o):
        return J2(o)*self.inv()

    def d(self):
        """derivative as a first-order quantity (f', f'', unknown) -- only the
        first two components are meaningful."""
        return self.v[1], self.v[2]


def direct_x12r(xv, av):
    """x^12 r from the uncancelled definition, by second-order jets in x."""
    X = J2(xv, 1, 0)
    Uu = J2(av)/(X*X)
    T = 1/(X*X*X*X*X)
    def up(cs):
        acc = J2(0)
        for c in reversed(cs):
            acc = acc*Uu + c
        return acc
    def pw(z, n):
        acc = J2(1)
        for _ in range(n):
            acc = acc*z
        return acc
    g2 = up(G2N)/(G2D[0]*pw(1 + Uu, G2D[1]))
    g4 = up(G4N)/(G4D[0]*pw(1 + Uu, G4D[1]))
    delta = T*g2 + T*T*g4
    Q = X*X*X + J2(av)*X
    # l = Q'/(2Q) + delta'/(1 + delta); l' needs Q'', delta''
    Qv, Q1, Q2 = Q.v
    dv, d1, d2 = delta.v
    lval = Q1/(2*Qv) + d1/(1 + dv)
    lp = (Q2*Qv - Q1*Q1)/(2*Qv*Qv) + (d2*(1 + dv) - d1*d1)/(1 + dv)**2
    r = Qv*(1 + dv)**2 - Qv - lp/2 + lval*lval/4
    return Fr(xv)**12*r


def eval_poly(p, uv, tv):
    acc = Fr(0)
    for (i, j), c in p.to_dict().items():
        acc += Fr(int(c.p), int(c.q))*uv**int(i)*tv**int(j)
    return acc


# ---- main --------------------------------------------------------------------

def main(argv):
    F, H, Den, N = residual()
    lists = poly_to_lists(N)
    need(N.degrees()[1] == 5, 'deg_t N = 5')
    need(N.degrees()[0] <= 21, 'deg_u N <= 21')
    need(all(int(c.q) == 1 for c in N.coeffs()), 'N has integer coefficients')
    lim = Fr(int(N.to_dict()[(0, 0)].p), 1)/(2**22*2048**2)
    need(lim == Fr(13844061, 32768), 'F(0,0) = 13844061/32768')
    data = {'note': 'x^12 r = N(u,t)/(2^22 (1+u)^11 H(u,t)^2), u = a/x^2, t = x^-5; '
                    'N = sum_j t^j n_j(u), n_j ascending in u; H likewise',
            'g2': {'num': G2N, 'den': list(G2D)}, 'g4': {'num': G4N, 'den': list(G4D)},
            'H': poly_to_lists(H), 'N': lists,
            'den_const': 2**22, 'den_exp_1pu': 11, 'den_exp_H': 2,
            'F00': '13844061/32768'}
    if '--write' in argv:
        with open(DATA, 'w') as fh:
            json.dump(data, fh, indent=1)
        print('wrote', DATA)
    else:
        stored = json.load(open(DATA))
        need(stored == data, 'residual_data.json differs from the recomputation')
        need(lists_to_poly(stored['N']) == N, 'stored N')
    print('identity  F_def = N / (2^22 (1+u)^11 H^2)  in Q(u,t): proved (exact)')
    print('  deg_u N = %d, deg_t N = %d, %d terms; F(0,0) = 13844061/32768'
          % (N.degrees()[0], N.degrees()[1], len(N.coeffs())))
    # chain-rule consistency at rational points
    pts = [(Fr(37, 10), Fr(-3, 7)), (Fr(11, 3), Fr(5, 2)), (Fr(29, 4), Fr(-41, 3)),
           (Fr(2), Fr(1)), (Fr(5), Fr(-7)), (Fr(13, 2), Fr(17, 5)), (Fr(34), Fr(150)),
           (Fr(38), Fr(-149)), (Fr(3), Fr(-1, 9)), (Fr(9, 7), Fr(2, 3)),
           (Fr(101, 10), Fr(-50)), (Fr(7, 3), Fr(-4))]
    for xv, av in pts:
        uv, tv = av/xv**2, 1/xv**5
        lhs = direct_x12r(xv, av)
        rhs = eval_poly(N, uv, tv)/eval_poly(Den, uv, tv)
        need(lhs == rhs, 'chain-rule check at x = %s, a = %s' % (xv, av))
    print('chain-rule step: x^12 r (jets in x) = N/Den at %d rational points' % len(pts))
    if '--dcert' in argv:
        sys.path.insert(0, os.path.join(HERE, '..', 'cap'))
        import dcert
        s = dcert.symbolic(4)
        need(s['k'] == 12, 'k = 12')
        gn = [[int(c.p) for c in gnn] for gnn, _ in s['g']]
        gd = [(int(d[1].p), d[2]) for _, d in s['g']]
        need(gn == [G2N, G4N] and gd == [G2D, G4D], 'dcert g_j')
        for (dn, dd), (gnn, gdd) in zip(s['dg'], s['g']):
            g = RF(sum((fmpq(c)*u**i for i, c in enumerate(gnn)), 0*ONE),
                   fmpq(gdd[1])*(1 + u)**gdd[2])
            dg = RF(sum((fmpq(c)*u**i for i, c in enumerate(dn)), 0*ONE),
                    fmpq(dd[1])*(1 + u)**dd[2])
            gp = RF(g.n.derivative('u')*g.d - g.n*g.d.derivative('u'), g.d*g.d)
            need((dg - gp).n.is_zero(), "dcert g_j' is the derivative of g_j")
        Nd = 0*ONE
        for c, i, j in s['F'][0]:
            Nd += c*u**i*t**j
        Dd = 0*ONE
        for c, i, j in s['F'][1]:
            Dd += c*u**i*t**j
        need(Nd*Den == N*Dd, 'dcert F = N/Den')
        const, facs = s['Fden']
        Df = fmpq(const)*ONE
        for e, hs in facs:
            Hf = 0*ONE
            for j, h in enumerate(hs):
                hp = (fmpq(h[1])*(1 + u)**h[2]) if isinstance(h, tuple) else \
                    sum((c*u**i for i, c in enumerate(h)), 0*ONE)
                Hf += hp*t**j
            Df *= Hf**e
        need(Df == Den, 'dcert factored denominator = 2^22 (1+u)^11 H^2')
        Nf = 0*ONE
        for j, nj in enumerate(s['Fnum']):
            Nf += sum((c*u**i for i, c in enumerate(nj)), 0*ONE)*t**j
        need(Nf == N, 'dcert t-split numerator = N')
        need(s['limit'] == fmpq(13844061, 32768), 'dcert limit')
        print("dcert.symbolic(4): g_j, g_j', F, factored denominator, t-split numerator "
              "equal the proved data exactly")
    if '--lean' in argv:
        check_lean(argv[argv.index('--lean') + 1], N, H)
    print('ALL CHECKS PASSED')


def check_lean(path, N, H):
    """compare the list literals `def <name>l : List (List ℤ) := [...]` of the Lean
    module with the polynomials of this script."""
    import ast
    import re
    src = open(path, encoding='utf-8').read()
    lists = {}
    for m in re.finditer(r'def (\w+)l : List \(List ℤ\) :=\s*(\[.*?\]\])\s*\n\s*\n', src, re.S):
        lists[m.group(1)] = ast.literal_eval(m.group(2).replace('\n', ' '))
    A = 2048*(1 + u)**6
    D0 = t*64*(1 + u)**3*upoly(G2N) + t*t*upoly(G4N)
    q, rem = divmod((1 + u)*(theta_poly(D0)*A - D0*theta_poly(A)), A)
    need(rem.is_zero(), 'D1 polynomial')
    M = (3 + u)*H + 2*q
    K = (1 + u)*H
    want = {'D0': D0, 'A': A, 'H': H, 'D1': q, 'M': M, 'K': K, 'N': N}
    need(set(lists) == set(want), 'Lean lists %s' % sorted(lists))
    for k, p in want.items():
        got = lists_to_poly([[str(c) for c in row] for row in lists[k]])
        need(got == p, 'Lean list %s' % k)
    print('Lean module %s: the 7 coefficient lists are the polynomials above'
          % os.path.basename(path))


if __name__ == '__main__':
    main(sys.argv[1:])
