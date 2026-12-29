# SPDX-License-Identifier: BSD-3-Clause
# Copyright (c) 2026, Mark Raugas
r"""
dcert.py -- certified (ball-arithmetic) evaluation of the lateral determinant
    D(a) = W[y_0, y_2](a),   y'' = (x^3 + a x) y   (b = 0, hbar = 1),
and of its a-jets (D, D', D''/2, ...), with python-flint (Arb in FLINT).
==============================================================================
Every number that can enter a statement is an Arb ball; floating point is used
only to choose step sizes, WKB-coordinate points and phases (a bad choice can
make a certification fail or be loose, never make it wrong).  The lemma
numbers below refer to RIGOUR.md in this folder.

Rigour chain
  1. Seed at x = R > 0 on the real axis (Lemmas R1-R4).  WKB approximant
        yhat = P^{-1/2} exp(-E(x) + J(x)),   P = sqrt(Q) (1 + delta),
     delta = delta_2 (+ delta_4): the WKB series through s_2 (or s_4),
     E = (2/5) x^{5/2} + a x^{1/2}, J(x) = int_x^oo (P - E').  The residual
     r = yhat''/yhat - Q is an exact rational function (Lemma R1, derived
     here with SymPy from P, not assumed).  The Volterra lemma R2 gives
        y_0 = yhat (1 + eps),  |eps|, |eps'/P| <= exp(V) - 1,
        V = int_R^oo |r/P| dx,
     provided Re P >= 0 on [R, oo) -- ASSERTED on balls here.  V is bounded
     by enclosing x^k r and x^{-3/2} P over all x >= R and the a-ball
     (Lemma R3; k = 7 for s_2, k = 12 for s_4).  J(R) is two/three
     convergent series in u = a/R^2 with explicit tails (Lemma R3).  The
     a-jets of eps, eps' and of the J tail are bounded by Cauchy's estimate
     on a disc of radius rho_a (Lemma R4), with sup |P| on that disc
     enclosed in ball arithmetic.
  2. Inward Taylor integration of y'' = Q y along [0, R], order N, exact
     dyadic steps, window-5 majorant tails (Lemma R5) in the weighted l^1
     norm of the jet algebra (submultiplicative, so the same lemma covers
     the a-jets), in WKB-adapted coordinates with exact diagonal phase
     stripping (Lemma R6: exact changes of coordinates).
  3. D(a) = y_0(0,a) w^{-2} y_0'(0, w a) - y_0'(0,a) y_0(0, w a),
     w = e^{2 pi i/5}  (Lemma R7: y_2(x,a) = y_0(w^{-2} x, w^{-4} a)).

Jets: a truncated power series in t (acb_series of length order+1) stands
for f(a + t); an acb ball a gives coefficient balls valid for every point of
the ball (inclusion isotonicity), which is what Krawczyk needs (Lemma R8).

API
  D_jet(a, order=1, ...)  -> (acb_series of D(a + t), info dict)
  D_ball(a, ...)          -> (acb ball of D(a), info)
  y0_origin(p, ...)       -> (y_0(0), y_0'(0)) as series in t for the
                             parameter jet p (an acb_series, linear in t)
  selftest(quick=False)   -> True/False (D(0), W[y_0,y_1], reflection)

Command line
  python dcert.py --selftest [--quick] [--prec BITS]
  python dcert.py --eval RE IM [--order K] [--prec BITS]
Runtime (1 core): --selftest --quick about 4 s, full self-test about 6 s
(both including about 3 s of SymPy set-up); one first-order jet of D about
0.3 s at prec 160.
Requirements: python-flint 0.9.0, sympy 1.14.0 (see requirements.txt).
"""
import cmath
import functools
import math
import sys
import time

from flint import acb, acb_series, arb, ctx, fmpq

__all__ = ['CertError', 'D_jet', 'D_ball', 'y0_origin', 'seed', 'selftest',
           'choose_R', 'omega']


class CertError(AssertionError):
    """A hypothesis of a lemma could not be certified (fail loudly)."""


def require(cond, msg):
    if not cond:
        raise CertError(msg)


def omega():
    return acb(0, 2*arb.pi()/5).exp()


def box(r):
    """acb box [-r, r] + i[-r, r] (contains the closed disc of radius r)."""
    r = arb(r).upper() if not isinstance(r, arb) else r.upper()
    return acb(arb(0, r), arb(0, r))


def upper(x):
    """an exact arb >= |x| for an arb/acb ball x (loud if not finite)."""
    u = abs(x).upper() if isinstance(x, acb) else abs(x).upper()
    require(u.is_finite(), "non-finite enclosure")
    return u


def cf(f):
    """coefficients of an acb_series, padded with zeros to its length."""
    c = f.coeffs()
    return c + [acb(0)]*(f.prec - len(c))


def norm1(f):
    """weighted l^1 norm (sigma = 1) of a jet: sum |f_j|, an upper bound."""
    return sum((upper(c) for c in cf(f)), arb(0))


# ---------------------------------------------------------------------------
# Symbolic layer (exact rational functions; Lemma R1).  Cached per process.
# ---------------------------------------------------------------------------

@functools.lru_cache(maxsize=None)
def symbolic(order):
    """Exact data for the WKB approximant through s_order (order 2 or 4).

    Returns a dict of integer polynomial coefficient lists:
      g[j] = (num, den) in u for delta = sum_j x^{-5j/2...}: delta = t g2(u)
             + t^2 g4(u), t = x^{-5}, u = a/x^2;
      dg[j]: u-derivatives of g[j];
      F = (num, den) in (u, t): x^k * r(x, a) with a = u x^2, t = x^{-5};
      k: the power (7 or 12).
    Everything is derived from the definitions; the identity of Lemma R1
    (residual of yhat = P^{-1/2} e^{-int P}) is used in the form
      r = Q (1 + delta)^2 - Q - (l'/2 - l^2/4),  l = P'/P = Q'/(2Q) + delta'/(1+delta),
    which is exact for any differentiable delta (RIGOUR.md, R1)."""
    import sympy as sp
    x, a, u, t = sp.symbols('x a u t')
    Q = x**3 + a*x
    L0 = sp.diff(Q, x)/(2*Q)
    d2 = sp.diff(Q, x, 2)/(8*Q**2) - 5*sp.diff(Q, x)**2/(32*Q**3)
    if order == 2:
        d, k, parts = d2, 7, [d2]
    elif order == 4:
        d4 = -d2**2/2 + (sp.diff(d2, x, 2) - L0*sp.diff(d2, x))/(4*Q)
        d, k, parts = d2 + d4, 12, [d2, d4]
    else:
        raise ValueError(order)
    l = L0 + sp.diff(d, x)/(1 + d)
    r = Q*(1 + d)**2 - Q - (sp.diff(l, x)/2 - l**2/4)
    out = {'k': k, 'order': order, 'g': [], 'dg': []}
    for j, dj in enumerate(parts, start=1):
        gj = sp.cancel(sp.together((dj*x**(5*j)).subs(a, u*x**2)))
        require(not gj.has(x), f"g_j depends on x: {gj}")
        n_, d_ = sp.fraction(gj)
        dgj = sp.cancel(sp.diff(gj, u))
        dn_, dd_ = sp.fraction(dgj)
        out['g'].append((_ucoeffs(n_, u), _onepu(d_, u)))
        out['dg'].append((_ucoeffs(dn_, u), _onepu(dd_, u)))
    F = sp.cancel(sp.together((r*x**k).subs(a, u*x**2)))
    num, den = sp.fraction(F)
    pn, pd = sp.Poly(num, x, u), sp.Poly(den, x, u)
    top = max(max(m[0] for m in pn.monoms()), max(m[0] for m in pd.monoms()))
    require(top % 5 == 0, "top degree not divisible by 5")
    def to_ut(p):
        terms = []
        for (ex, eu), c in zip(p.monoms(), p.coeffs()):
            require((top - ex) % 5 == 0, "exponent not congruent mod 5")
            terms.append((fmpq(int(sp.numer(c)), int(sp.denom(c))), eu, (top - ex)//5))
        return terms
    out['F'] = (to_ut(pn), to_ut(pd))
    # the denominator of F at t = 0 must not vanish identically
    require(any(e == 0 for _, _, e in out['F'][1]), "no constant term in F")
    # lim_{x -> oo} x^k r = F(0, 0) (13041/1024 for s_2, 13844061/32768 for s_4)
    n00 = sum((c for c, i, j in out['F'][0] if i == 0 and j == 0), fmpq(0))
    d00 = sum((c for c, i, j in out['F'][1] if i == 0 and j == 0), fmpq(0))
    # structured form for the enclosure (Lemma R3): numerator as sum_j t^j n_j(u),
    # denominator factored over Q as const * prod_i H_i(u, t)^{e_i}, each
    # H_i = sum_j t^j h_ij(u) (exact; re-expanded and compared below)
    Nut = sum(arb_free_rat(c)*u**i*t**j for c, i, j in out['F'][0])
    Dut = sum(arb_free_rat(c)*u**i*t**j for c, i, j in out['F'][1])
    const, facs = sp.factor_list(Dut, u, t)
    require(sp.expand(const*sp.prod([f**e for f, e in facs]) - Dut) == 0,
            "factorisation check failed")
    out['Fnum'] = _tsplit(Nut, u, t)
    out['Fden'] = (fmpq(int(sp.numer(const)), int(sp.denom(const))),
                   [(int(e), _tsplit(f, u, t)) for f, e in facs])
    out['limit'] = n00/d00
    # exact spot checks (rational arithmetic) of the data actually used:
    # x^k r(x, a) from the uncancelled definition vs. the structured form
    for xv, av in [(fmpq(37, 10), fmpq(-3, 7)), (fmpq(11, 3), fmpq(5, 2)),
                   (fmpq(29, 4), fmpq(-41, 3))]:
        direct = (r*x**k).subs({x: sp.Rational(int(xv.p), int(xv.q)),
                                a: sp.Rational(int(av.p), int(av.q))})
        direct = fmpq(int(sp.numer(direct)), int(sp.denom(direct)))
        uv, tv = av/xv**2, 1/xv**5
        require(direct == _ut_exact(out, uv, tv), "residual data mismatch")
        # and delta, delta' from g_j, g_j' (used for the seed at x = R)
        dd = sp.diff(d, x).subs({x: sp.Rational(int(xv.p), int(xv.q)),
                                  a: sp.Rational(int(av.p), int(av.q))})
        dv = d.subs({x: sp.Rational(int(xv.p), int(xv.q)),
                     a: sp.Rational(int(av.p), int(av.q))})
        dsum, ddsum = fmpq(0), fmpq(0)
        for j, ((gn, gd), (dn, dd_)) in enumerate(zip(out['g'], out['dg']), start=1):
            gj, dgj = _uq(gn, uv)/_uq(gd, uv), _uq(dn, uv)/_uq(dd_, uv)
            dsum += gj/xv**(5*j)
            ddsum += (-5*j*gj - 2*uv*dgj)/xv**(5*j + 1)
        require(dsum == fmpq(int(sp.numer(dv)), int(sp.denom(dv))), "delta mismatch")
        require(ddsum == fmpq(int(sp.numer(dd)), int(sp.denom(dd))), "delta' mismatch")
    return out


def _uq(cs, uv):
    """exact value of a coefficient list (or ('1+u', c, m)) at a rational u."""
    if isinstance(cs, tuple):
        return cs[1]*(1 + uv)**cs[2]
    return sum((c*uv**i for i, c in enumerate(cs)), fmpq(0))


def _ut_exact(out, uv, tv):
    num = sum((_uq(nj, uv)*tv**j for j, nj in enumerate(out['Fnum'])), fmpq(0))
    const, facs = out['Fden']
    den = const
    for e, hs in facs:
        den *= sum((_uq(h, uv)*tv**j for j, h in enumerate(hs)), fmpq(0))**e
    return num/den


def arb_free_rat(c):
    import sympy as sp
    return sp.Rational(int(c.p), int(c.q))


def _tsplit(expr, u, t):
    """[n_0(u), n_1(u), ...] (fmpq coefficient lists) with expr = sum_j t^j n_j(u)."""
    import sympy as sp
    pt = sp.Poly(sp.expand(expr), t)
    out = []
    for j in range(pt.degree() + 1):
        cj = pt.coeff_monomial(t**j)
        out.append(_ucoeffs(cj, u) if cj != 0 else [fmpq(0)])
    return out


def _ucoeffs(expr, u):
    import sympy as sp
    p = sp.Poly(sp.expand(expr), u)
    cs = p.all_coeffs()[::-1]
    return [fmpq(int(sp.numer(c)), int(sp.denom(c))) for c in cs]


def _onepu(den, u):
    """den = c (1 + u)^m exactly: returns ('1+u', c, m) (checked)."""
    import sympy as sp
    m = sp.degree(den, u)
    c = sp.Poly(den, u).LC()
    require(sp.expand(den - c*(1 + u)**m) == 0, f"denominator not c(1+u)^m: {den}")
    return ('1+u', fmpq(int(sp.numer(c)), int(sp.denom(c))), int(m))


def _upoly(cs, u):
    """Horner for a polynomial with fmpq coefficients at u (acb or series);
    a denominator c (1 + u)^m is evaluated in that factored form."""
    if isinstance(cs, tuple) and cs[0] == '1+u':
        return arb(cs[1])*(1 + u)**cs[2]
    acc = None
    for c in reversed(cs):
        cc = arb(c)
        acc = cc if acc is None else acc*u + cc
    return acc


# ---------------------------------------------------------------------------
# Seed (Lemmas R1-R4)
# ---------------------------------------------------------------------------

def _enclose_on_tail(sym, R, abig):
    """For all x >= R and a in abig: returns (C, c, rePmin) with
    C >= sup |x^k r|, c <= inf |x^{-3/2} P|, rePmin <= inf Re x^{-3/2} P.
    Uses u in a box containing {a/x^2} and t in [0, R^{-5}] (Lemma R3)."""
    Ra = arb(R)
    q = (upper(abig)/Ra**2).upper()
    # round q up to a short dyadic, so that the sub-box centres are exact
    qd = arb((math.ceil(float(q)*2**30) + 1)/2**30)
    require(qd >= q, "dyadic rounding of q")
    q = qd
    require(q*arb(2).sqrt() < arb(fmpq(1, 4)),
            "need sqrt(2)|a|/R^2 < 1/4 (seed region)")
    thi = (1/Ra**5).upper()
    tb = arb(thi/2, thi/2)                    # [0, R^-5] exactly covered
    # subdivide the u-box (dependency control): 4 x 4 sub-boxes
    nsub = 4
    C = arb(0)
    cmin = None
    remin = None
    h = q/nsub                                # exact (division by 4)
    for i in range(nsub):
        for j in range(nsub):
            cr = -q + h*(2*i + 1)
            ci = -q + h*(2*j + 1)
            require(cr.rad() == 0 and ci.rad() == 0 and h.rad() == 0,
                    "sub-box centres must be exact")
            ub = acb(arb(cr, h), arb(ci, h))  # the 16 boxes cover [-q, q]^2
            Cij = _resid_mag(sym, acb(cr, ci), (h*arb(2).sqrt()).upper(), thi)
            C = Cij if Cij > C else C
            Pn = _Pnorm(sym, ub, tb)
            require(Pn.real > 0, "Re P > 0 not certified on [R, oo)")
            cl = abs(Pn).lower()
            rl = Pn.real.lower()
            cmin = cl if cmin is None or cl < cmin else cmin
            remin = rl if remin is None or rl < remin else remin
    require(cmin > 0, "|P| x^{-3/2} not bounded below")
    return C, cmin, remin, q


def _taylor_shift(cs, c):
    """coefficients b_k (acb balls) of p(c + w) = sum b_k w^k, p with fmpq
    coefficients cs (ascending), c an acb point."""
    b = [acb(arb(x)) for x in cs]
    n = len(b)
    for i in range(n - 1):
        for j in range(n - 2, i - 1, -1):
            b[j] = b[j] + c*b[j + 1]
    return b


def _mag_up(cs, c, rho):
    """>= sup_{|w| <= rho} |p(c + w)|."""
    b = _taylor_shift(cs, c)
    return sum((upper(bk)*rho**k for k, bk in enumerate(b)), arb(0)).upper()


def _mag_low(cs, c, rho):
    """<= inf_{|w| <= rho} |p(c + w)| (may be <= 0: then useless)."""
    b = _taylor_shift(cs, c)
    lo = abs(b[0]).lower()
    for k in range(1, len(b)):
        lo = lo - upper(b[k])*rho**k
    return lo.lower()


def _resid_mag(sym, c, rho, thi):
    """>= sup |x^k r| over u in the disc |u - c| <= rho and t in [0, thi]
    (Lemma R3): |N| <= sum_j thi^j sup|n_j|, |H_i| >= inf|h_i0| - sum_{j>=1}
    thi^j sup|h_ij|."""
    num = arb(0)
    for j, nj in enumerate(sym['Fnum']):
        num += _mag_up(nj, c, rho)*thi**j
    const, facs = sym['Fden']
    den = abs(arb(const))
    for e, hs in facs:
        lo = _mag_low(hs[0], c, rho)
        for j in range(1, len(hs)):
            lo = lo - _mag_up(hs[j], c, rho)*thi**j
        lo = arb(lo).lower()
        require(lo > 0, "residual denominator factor not bounded away from 0")
        den = den*lo**e
    return (num.upper()/den).upper()


def _Pnorm(sym, u, t):
    """x^{-3/2} P = sqrt(1+u) (1 + t g2(u) + t^2 g4(u)) on balls."""
    d = acb(0)
    for j, (gn, gd) in enumerate(sym['g'], start=1):
        d += t**j*_upoly(gn, u)/_upoly(gd, u)
    return (1 + u).sqrt()*(1 + d)


def eta_bound(sym, R, abig):
    """eta >= exp(V) - 1 for every a in abig, and V itself (Lemmas R2, R3)."""
    C, c, rem, q = _enclose_on_tail(sym, R, abig)
    k = sym['k']
    Ra = arb(R)
    # |r/P| <= (C/c) x^{-k-3/2};  int_R^oo x^{-k-3/2} dx = R^{-k-1/2}/(k + 1/2)
    V = C/c/(Ra.sqrt()*Ra**k)/(k + arb(fmpq(1, 2)))
    V = V.upper()
    eta = (V.exp() - 1).upper()
    require(eta.is_finite(), "eta not finite")
    return eta, V, {'C': C, 'c': c, 'rePmin': rem, 'q': q}


@functools.lru_cache(maxsize=None)
def _jseries(order, K, prec):
    """Taylor coefficients (balls) of S_j(u) = sqrt(1+u) g_j(u), j = 1..,
    and Cauchy bounds M_j >= sup_{|u|<=1/2} |S_j| (box enclosure)."""
    sym = symbolic(order)
    old, oldcap = ctx.prec, ctx.cap
    ctx.prec = prec
    # series arithmetic truncates at ctx.cap terms (python-flint default 10),
    # whatever prec= the operands carry: raise it, and check the length below
    ctx.cap = max(oldcap, K + 2)
    try:
        u = acb_series([0, 1], prec=K + 1)
        sq = (1 + u).sqrt()
        S, M = [], []
        for gn, gd in sym['g']:
            Sj = sq*_upoly(gn, u)/_upoly(gd, u)
            cs = cf(Sj)[:K + 1]
            require(len(cs) == K + 1, f"S_j has {len(cs)} terms, not K+1 = {K + 1}")
            S.append(cs)
            # |S_j| <= |1+u|^{1/2} |num(u)| / (c |1+u|^m): magnitudes, not
            # rectangular powers (which overestimate badly on boxes)
            def mag(v, gn=gn, gd=gd):
                w = abs(1 + v)
                wl = w.lower()
                require(wl > 0, "1 + u vanishes on the box")
                return arb(w.upper().sqrt().upper()*upper(_upoly(gn, v))
                           / (arb(gd[1]).abs_lower()*wl**gd[2]))
            M.append(_sup_on_box(mag, arb(fmpq(1, 2)), 8))
    finally:
        ctx.prec, ctx.cap = old, oldcap
    return S, M


def _sup_on_box(fn, r, nsub):
    """an upper bound for sup |fn| on the box [-r, r]^2 (r a short dyadic),
    by enclosing fn on nsub x nsub exact sub-boxes (maximum principle: the
    box contains the closed disc of radius r)."""
    h = r/nsub
    best = arb(0)
    for i in range(nsub):
        for j in range(nsub):
            cr = -r + h*(2*i + 1)
            ci = -r + h*(2*j + 1)
            require(cr.rad() == 0 and ci.rad() == 0 and h.rad() == 0,
                    "sub-box centres must be exact")
            v = upper(fn(acb(arb(cr, h), arb(ci, h))))
            best = v if v > best else best
    return best


def _binom_half(K):
    out = [arb(1)]
    b = arb(1)
    for k in range(1, K + 1):
        b = b*(arb(fmpq(1, 2)) - (k - 1))/k
        out.append(b)
    return out


def seed(p, R, order=4, rho_a=4.0, K=80):
    """Certified jets of (y_0(R), y_0'(R)) for the parameter jet p.

    p: acb_series in t, p = p0 + p1 t (p0 may be a ball).  The returned
    series enclose the Taylor coefficients in t of y_0(R, p(t)) for every
    point of the ball p0.  Returns (y, yp, info)."""
    sym = symbolic(order)
    cs = cf(p)
    L = len(cs)
    p0 = cs[0]
    p1 = cs[1] if L > 1 else acb(0)
    for c in cs[2:]:
        require(c == 0, "parameter jet must be linear in t")
    Ra = arb(R)
    sR = Ra.sqrt()
    jets = L                                   # series length
    # --- Olver/Volterra bound on X and on the Cauchy disc (R2-R4)
    eta0, V0, enc0 = eta_bound(sym, R, p0)
    rho = arb(rho_a)
    abig = p0 + box(rho)
    eta_b, Vb, encb = eta_bound(sym, R, abig)
    # --- the approximant at x = R as jets
    u = p*(1/Ra**2)
    q0 = (upper(p0)/Ra**2).upper()
    qb = (upper(abig)/Ra**2).upper()
    require(2*qb < 1, "need 2|a|/R^2 < 1 for the J series")
    sq = (1 + u).sqrt()
    delta = acb_series([0], prec=jets)         # delta(R, a)
    ddelta = acb_series([0], prec=jets)        # d delta/dx at x = R
    for j, ((gn, gd), (dn, dd)) in enumerate(zip(sym['g'], sym['dg']), start=1):
        gj = _upoly(gn, u)/_upoly(gd, u)
        dgj = _upoly(dn, u)/_upoly(dd, u)
        tj = 1/Ra**(5*j)
        delta = delta + gj*tj
        # d/dx [x^{-5j} g_j(a/x^2)] = x^{-5j-1} (-5j g_j(u) - 2 u g_j'(u))
        ddelta = ddelta + (gj*(-5*j) - u*dgj*2)*(tj/Ra)
    P = sq*(1 + delta)*(sR*Ra)
    L0 = (3 + u)/((1 + u)*(2*Ra))
    lP = L0 + ddelta/(1 + delta)               # P'/P at x = R
    E = arb(2)/5*sR**5 + p*sR
    # J(R) truncated (exact jets) + tails (R3), tails' jets by Cauchy (R4)
    Jr = acb_series([0], prec=jets)
    bh = _binom_half(K)
    pk = p*p
    for k in range(2, K + 1):
        Jr = Jr + pk*(bh[k]*sR**5/Ra**(2*k)/(2*k - arb(fmpq(5, 2))))
        pk = pk*p
    S, M = _jseries(order, K, ctx.prec)
    for j, Sj in enumerate(S, start=1):
        e = 5*j - arb(fmpq(5, 2))              # 5/2 (j = 1), 15/2 (j = 2)
        pk = acb_series([1], prec=jets)
        for k in range(K + 1):
            Jr = Jr + pk*(Sj[k]/(sR**(10*j - 5)*Ra**(2*k))/(2*k + e))
            pk = pk*p
    def jtail(q):
        t = sR**5*q**(K + 1)/(1 - q)
        for j, Mj in enumerate(M, start=1):
            t += Mj/sR**(10*j - 5)*(2*q)**(K + 1)/(1 - 2*q)
        return t.upper()
    Jr = Jr + _cauchy_series(jtail(q0), jtail(qb), upper(p1), rho, jets)
    yh = P.rsqrt()*(Jr - E).exp()
    yhp = yh*(-lP/2 - P)
    # eps, eps' as jets (R2 pointwise, R4 Cauchy for t-derivatives)
    eps = _cauchy_series(eta0, eta_b, upper(p1), rho, jets)
    Pb = upper(sR**3*_Pnorm(sym, abig/Ra**2, 1/Ra**5))   # sup |P(R, a)|, a in abig
    P0 = upper(cf(P)[0])
    phi = _cauchy_series((P0*eta0).upper(), (Pb*eta_b).upper(), upper(p1), rho, jets)
    y = yh*(1 + eps)
    yp = yhp*(1 + eps) + yh*phi
    info = {'R': R, 'order': order, 'eta': float(eta0), 'V': float(V0),
            'eta_disc': float(eta_b), 'rho_a': float(rho), 'q': float(q0),
            'C_resid': float(enc0['C']), 'c_Plow': float(enc0['c']),
            'rePmin': float(enc0['rePmin']), 'K_J': K}
    return y, yp, info


def _cauchy_series(b0, bdisc, p1abs, rho, length):
    """series with coefficient boxes: |c_0| <= b0, |c_k| <= bdisc (|p1|/rho)^k."""
    cs = [box(b0)]
    for kk in range(1, length):
        cs.append(box((bdisc*(p1abs/rho)**kk).upper()))
    return acb_series(cs, prec=length)


def choose_R(amag, order=4, eta_target=1e-17, Rmin=16, Rmax=200):
    """Non-rigorous choice: the smallest R (step 2) with float estimate of
    eta below target; the certified eta is recomputed in seed()."""
    k = 12 if order == 4 else 7
    lim = 13844061/32768 if order == 4 else 13041/1024
    R = Rmin
    while R < Rmax:
        q = amag/R**2
        if q*math.sqrt(2) < 0.2:
            est = 3*lim*(1 + 20*q)/(k + 0.5)*R**(-0.5 - k)
            if est < eta_target:
                return R
        R += 2
    return Rmax


# ---------------------------------------------------------------------------
# Inward Taylor integration (Lemmas R5, R6)
# ---------------------------------------------------------------------------

def _column(q0, q1, q2, N, init_y, init_yp, rho, Qhat, L):
    """Taylor step from c to c - rho of y'' = (q0 + q1 h + q2 h^2 + h^3) y
    (h = x - c) for one exact initial vector; returns (y, y', tail0, tail1)
    with the rigorous tails of Lemma R5 in the jet norm."""
    co = [init_y, init_yp]
    for k in range(N):
        tt = q0*co[k]
        if k >= 1:
            tt = tt + q1*co[k - 1]
        if k >= 2:
            tt = tt + co[k - 2]*q2
        if k >= 3:
            tt = tt + co[k - 3]
        co.append(tt/((k + 2)*(k + 1)))
    Mx = arb(0)
    rpk = rho**(N - 3)
    for k in range(N - 3, N + 2):
        Tk = (norm1(co[k])*rpk).upper()
        Mx = Tk if Tk > Mx else Mx
        rpk = rpk*rho
    theta = (rho**2*Qhat/((N + 1)*(N + 2))).upper()
    require(theta < arb(fmpq(1, 2)), "Taylor step too large (theta >= 1/2)")
    one = 1 - theta
    t0 = (5*Mx*theta/one).upper()
    t1 = (Mx/rho*(5*(N + 4)*theta/one + 25*theta**2/one**2)).upper()
    h = -rho
    yv = co[N + 1]
    for k in range(N, -1, -1):
        yv = yv*h + co[k]
    ypv = co[N + 1]*(N + 1)
    for k in range(N, 0, -1):
        ypv = ypv*h + co[k]*k
    return yv, ypv, t0, t1


def _addbox(f, r, L):
    return f + acb_series([box(r)]*L, prec=L)


def _kpoint(c, amid, kprev=None):
    """point value (exact acb) of sqrt(Q(c)), continuous branch; 1 if |Q|<1."""
    Qm = complex(c**3 + amid*c)
    if abs(Qm) < 1.0:
        return acb(1), None
    k = Qm**0.5
    if kprev is not None and abs(k + kprev) < abs(k - kprev):
        k = -k
    return acb(k.real, k.imag), k


def _Tm(k):
    return [[acb(1), acb(1)], [-k, k]]


def _Ti(k):
    i2k = 1/(2*k)
    return [[acb(fmpq(1, 2)), -i2k], [acb(fmpq(1, 2)), i2k]]


GRID = 2.0**-30


def y0_origin(p, R=None, order=4, N=80, kappa=4.0, rho_a=4.0, adaptive=True,
              stats=None):
    """Jets of (y_0(0, p(t)), y_0'(0, p(t))) and info (seed + integration)."""
    cs = cf(p)
    L = len(cs)
    p0 = cs[0]
    amid = complex(float(p0.real.mid()), float(p0.imag.mid()))
    if R is None:
        R = choose_R(abs(amid) + rho_a, order)
    y, yp, info = seed(p, R, order=order, rho_a=rho_a)
    prec = ctx.prec
    # step control (non-rigorous): keep each step's tail far below the seed
    # error eta (and above the working precision)
    tol_hi = max(info['eta']*2.0**-24, 2.0**(-(prec - 16)))
    tol_lo = tol_hi*2.0**-30
    kmax = min(0.6*math.sqrt((N + 1)*(N + 2)/2.0), 16.0)
    c = arb(R)
    xf = float(R)
    kc, kf = _kpoint(xf, amid)
    T0 = _Ti(kc)
    z = [y*T0[0][0] + yp*T0[0][1], y*T0[1][0] + yp*T0[1][1]]
    th0 = arb(0)
    th1 = arb(0)
    steps = 0
    retries = 0
    kap = kappa
    pa = abs(amid)
    while xf > 0:
        Qe = xf**3 + pa*xf + 3*xf**2 + 3*xf + 1 + pa
        rf = min(kap/math.sqrt(Qe), 1.0, xf)
        cnf = math.floor((xf - rf)/GRID)*GRID if rf < xf else 0.0
        if cnf <= 0 or xf - rf < GRID:
            cnf = 0.0
        require(cnf < xf, "step size underflow")
        cn = arb(cnf)
        rho = c - cn
        require(rho.rad() == 0 and c.rad() == 0, "step points must be exact")
        q0 = p*c + c**3
        q1 = p + 3*c**2
        q2 = 3*c
        Qhat = (norm1(q0) + norm1(q1)*rho + q2*rho**2 + rho**3).upper()
        one = acb_series([1], prec=L)
        zero = acb_series([0], prec=L)
        y1, y1p, a0, a1 = _column(q0, q1, q2, N, one, zero, rho, Qhat, L)
        y2, y2p, b0, b1 = _column(q0, q1, q2, N, zero, one, rho, Qhat, L)
        if adaptive and cnf > 0:
            sc = min(abs(complex(float(cf(v)[0].real.mid()),
                                 float(cf(v)[0].imag.mid()))) for v in (y1, y2p))
            rel = max(float(a0), float(a1), float(b0), float(b1))/max(sc, 1e-300)
            if rel > tol_hi and retries < 50:
                kap *= 0.7
                retries += 1
                continue
            if rel < tol_lo:
                kap = min(kap*1.15, kmax)
        y1 = _addbox(y1, a0, L)
        y1p = _addbox(y1p, a1, L)
        y2 = _addbox(y2, b0, L)
        y2p = _addbox(y2p, b1, L)
        if cnf > 0:
            kn, kf = _kpoint(cnf, amid, kf)
        else:
            kn, kf = acb(1), None
        A = _Ti(kn)
        B = _Tm(kc)
        Phi = [[y1, y2], [y1p, y2p]]
        PB = [[Phi[i][0]*B[0][j] + Phi[i][1]*B[1][j] for j in range(2)] for i in range(2)]
        G = [[PB[0][j]*A[i][0] + PB[1][j]*A[i][1] for j in range(2)] for i in range(2)]
        g00 = cf(G[0][0])[0]
        g11 = cf(G[1][1])[0]
        p0h = cmath.phase(complex(float(g00.real.mid()), float(g00.imag.mid())))
        p1h = cmath.phase(complex(float(g11.real.mid()), float(g11.imag.mid())))
        e0 = acb(0, -p0h).exp()
        e1 = acb(0, -p1h).exp()
        rel_ = acb(0, -(th0 - th1)).exp()
        z = [G[0][0]*e0*z[0] + G[0][1]*(e0*rel_)*z[1],
             G[1][0]*(e1/rel_)*z[0] + G[1][1]*e1*z[1]]
        th0 += p0h
        th1 += p1h
        c, xf, kc = cn, cnf, kn
        steps += 1
    z = [z[0]*acb(0, th0).exp(), z[1]*acb(0, th1).exp()]
    B = _Tm(kc)
    yo = z[0]*B[0][0] + z[1]*B[0][1]
    ypo = z[0]*B[1][0] + z[1]*B[1][1]
    info.update({'steps': steps, 'retries': retries, 'N': N, 'prec': prec,
                 'kappa_final': kap})
    return yo, ypo, info


# ---------------------------------------------------------------------------
# The determinant (Lemma R7)
# ---------------------------------------------------------------------------

def D_jet(a, order=1, R=None, wkb=4, N=80, rho_a=4.0):
    """Taylor jet of D at the acb ball a: series sum_k D^{(k)}(a) t^k / k!
    (coefficient balls valid for every point of the ball).  Returns
    (series, info)."""
    a = acb(a)
    L = order + 1
    require(L <= ctx.cap, f"jet length {L} exceeds the series cap {ctx.cap}")
    w = omega()
    pa = acb_series([a, 1], prec=L)
    pb = acb_series([w*a, w], prec=L)
    y, yp, i1 = y0_origin(pa, R=R, order=wkb, N=N, rho_a=rho_a)
    z, zp, i2 = y0_origin(pb, R=R, order=wkb, N=N, rho_a=rho_a)
    Dv = y*zp*(w**-2) - yp*z
    info = {'eta': max(i1['eta'], i2['eta']), 'R': (i1['R'], i2['R']),
            'steps': i1['steps'] + i2['steps'], 'prec': ctx.prec, 'N': N,
            'wkb_order': wkb, 'rho_a': rho_a, 'seed': (i1, i2)}
    return Dv, info


def D_ball(a, **kw):
    s, info = D_jet(a, order=0, **kw)
    return cf(s)[0], info


def W01_ball(a, **kw):
    """W[y_0, y_1](a) = y_0(0,a) w^{-1} y_0'(0, w^{-2} a) - y_0'(0,a) y_0(0, w^{-2} a)."""
    a = acb(a)
    w = omega()
    pa = acb_series([a], prec=1)
    pb = acb_series([a*w**-2], prec=1)
    y, yp, _ = y0_origin(pa, **kw)
    z, zp, _ = y0_origin(pb, **kw)
    return cf(y*zp*(1/w) - yp*z)[0]


# ---------------------------------------------------------------------------
# Self-tests
# ---------------------------------------------------------------------------

def _rr(x):
    """relative radius (float, for display only)."""
    m = float(abs(x).mid())
    return float(abs(x).rad())/m if m else float('inf')


def selftest(quick=False, verbose=True):
    def say(*s):
        if verbose:
            print(*s)
            sys.stdout.flush()
    ok = True
    w = omega()
    # (1) D(0) = (1 + w) 2 e^{-i pi/10} = 4 cos(pi/5) e^{i pi/10}; jets to order 2
    t = time.time()
    s, info = D_jet(acb(0), order=2)
    D0 = cf(s)[0]
    exact = (1 + w)*2*acb(0, -arb.pi()/10).exp()
    good = D0.overlaps(exact)
    ok &= good
    say(f"D(0) = {D0.str(16, radius=False)} (rel. radius {_rr(D0):.1e}); "
        f"(1+w) 2 e^(-i pi/10) = {exact.str(16, radius=False)}; overlap: {good}"
        f"  [eta {info['eta']:.1e}, R {info['R'][0]}, {info['steps']} steps, {time.time()-t:.1f} s]")
    z1 = cf(s)[1]/D0
    say(f"  zeta_D(1) = D'(0)/D(0) = {z1.str(12, radius=False)} (rel. radius {_rr(z1):.1e}); "
        f"D''(0) = {(2*cf(s)[2]).str(12, radius=False)} (rel. radius {_rr(cf(s)[2]):.1e})")
    # y0(0), y0'(0) at a = 0 against the Gamma closed forms
    y, yp, _ = y0_origin(acb_series([acb(0)], prec=1))
    g = (arb(5)*arb.pi()).sqrt()
    cy = arb(fmpq(1, 5)).gamma()*arb(5)**fmpq(1, 5)/g
    cyp = arb(fmpq(-1, 5)).gamma()*arb(5)**fmpq(-1, 5)/g
    good = cf(y)[0].overlaps(acb(cy)) and cf(yp)[0].overlaps(acb(cyp))
    ok &= good
    say(f"y0(0) = {cf(y)[0].real.str(16, radius=False)}, y0'(0) = {cf(yp)[0].real.str(16, radius=False)}"
        f" (rel. radii {_rr(cf(y)[0]):.1e}, {_rr(cf(yp)[0]):.1e}); Gamma(1/5), Gamma(-1/5) forms contained: {good}")
    # (2) W[y0, y1] = 2 i e^{-i pi/5}, independent of a
    Wex = 2*acb(0, 1)*acb(0, -arb.pi()/5).exp()
    pts = [acb(0)] if quick else [acb(0), acb(2, 3), acb(-6.25)]
    for a in pts:
        t = time.time()
        Wv = W01_ball(a)
        good = Wv.overlaps(Wex)
        ok &= good
        say(f"W[y0,y1]({a.str(4, radius=False)}) = {Wv.str(15, radius=False)} (rel. radius {_rr(Wv):.1e});"
            f" 2i e^(-i pi/5) overlap: {good}  [{time.time()-t:.1f} s]")
    # (3) reflection D(w^{-1} conj a) = -w^3 conj D(a)
    pts = [acb(3, 1)] if quick else [acb(3, 1), acb(-6.25), acb(0, 10), acb(-20, 5)]
    for a in pts:
        t = time.time()
        Da, _ = D_ball(a)
        Db, _ = D_ball(a.conjugate()/w)
        rhs = -w**3*Da.conjugate()
        good = Db.overlaps(rhs)
        ok &= good
        say(f"reflection at a = {a.str(4, radius=False)}: D(w^-1 conj a) = {Db.str(12, radius=False)},"
            f" -w^3 conj D(a) = {rhs.str(12, radius=False)} (rel. radii {_rr(Db):.1e}, {_rr(rhs):.1e});"
            f" overlap: {good}  [{time.time()-t:.1f} s]")
    # (4) large |a|: y0(0, a), y0'(0, a) independent of the seed radius R.
    # Run at 300 bits: at 160 bits the inward integration widens the balls
    # past a truncation error of 1e-14 in J(R), which this test must expose
    a = acb(-149.12795026365)
    t = time.time()
    pa = acb_series([a], prec=1)
    old = ctx.prec
    ctx.prec = 300
    try:
        v1 = y0_origin(pa, R=38, N=120)
        v2 = y0_origin(pa, R=56, N=120)
    finally:
        ctx.prec = old
    good = cf(v1[0])[0].overlaps(cf(v2[0])[0]) and cf(v1[1])[0].overlaps(cf(v2[1])[0])
    ok &= good
    say(f"y0(0, a), y0'(0, a) at a = {a.str(8, radius=False)}: R = 38 and R = 56 overlap: {good}"
        f" (rel. radii {_rr(cf(v1[0])[0]):.1e}, {_rr(cf(v2[0])[0]):.1e})  [{time.time()-t:.1f} s]")
    say(f"selftest {'PASSED' if ok else 'FAILED'}")
    return ok


def main(argv):
    def opt(name, default):
        return argv[argv.index(name) + 1] if name in argv else default
    ctx.prec = int(opt('--prec', '160'))
    if '--selftest' in argv:
        return 0 if selftest(quick='--quick' in argv) else 1
    if '--eval' in argv:
        i = argv.index('--eval')
        a = acb(arb(argv[i + 1]), arb(argv[i + 2]))
        order = int(opt('--order', '1'))
        t = time.time()
        s, info = D_jet(a, order=order)
        for k, ck in enumerate(cf(s)):
            print(f"D^({k})/{k}! = {ck.str(20, radius=True)}")
        print(f"eta {info['eta']:.2e}  R {info['R']}  steps {info['steps']}  {time.time()-t:.1f}s")
        return 0
    print(__doc__)
    return 0


if __name__ == '__main__':
    sys.exit(main(sys.argv[1:]))
