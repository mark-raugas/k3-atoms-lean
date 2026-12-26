r"""
gen_qp_data.py -- generate the polynomial data of K3Atoms/QuantumPeriods.lean.

Run with any Python that has sympy:
    python3 scripts/gen_qp_data.py > qp_data.txt
    python3 scripts/fill_qp_template.py scripts/QuantumPeriods.lean.in qp_data.txt \
        > K3Atoms/QuantumPeriods.lean      # reproduces the file byte for byte

Conventions (paper, subsec:det-qp): Q = x^3 + a x + b, y^2 = Q,
Delta = 4a^3 + 27b^2.  WKB/Riccati: Q = hbar P' + P^2, P = sum hbar^k s_k,
s_0 = y, s_n = N_n / y^(3n-1) for n >= 1 with N_n in Q[a,b][x].
Polynomial form of the recursion (n >= 2):
    2 N_n = -(N_{n-1}' Q - ((3n-4)/2) N_{n-1} Q') - sum_{i=1}^{n-1} N_i N_{n-i}.
Griffiths--Dwork: Delta^j N_{2k} = (alpha + beta x) Q^p + P' Q - (e/2) P Q'
with (k, j, p, e) = (1, 1, 2, 3) for Z2 and (2, 3, 5, 9) for Z4.
Uniqueness: multipliers lambda_m with
    Delta^j * alpha = sum_m lambda_m * E_m,  Delta^j * beta = sum_m mu_m * E_m,
where E_m is the x^m coefficient equation of
    (alpha + beta x) Q^p = R' Q - (e/2) R Q'   (deg R <= D).
Nothing here is trusted by Lean: every identity is re-proved there.
"""
import sympy as sp

x, a, b = sp.symbols('x a b')
Q = x**3 + a*x + b
Qp = sp.diff(Q, x)
Delta = 4*a**3 + 27*b**2

N = {1: sp.expand(-Qp/4)}
for n in range(2, 5):
    acc = -(sp.diff(N[n-1], x)*Q - sp.Rational(3*n-4, 2)*N[n-1]*Qp) \
          - sum(N[i]*N[n-i] for i in range(1, n))
    N[n] = sp.expand(acc/2)

def certificate(k, j, p, e, A, B):
    R = sp.Poly(sp.expand(Delta**j*N[2*k] - (A + B*x)*Q**p), x)
    P = sp.Integer(0)
    while not R.is_zero and R.degree() >= 2:
        d = R.degree(); i = d - 2
        c = R.coeff_monomial(x**d)/(i - sp.Rational(3*e, 2))
        t = c*x**i
        P += t
        R = sp.Poly(sp.expand(R.as_expr() - (sp.diff(t, x)*Q - sp.Rational(e, 2)*t*Qp)), x)
    rem = sp.expand(R.as_expr()) if not R.is_zero else 0
    return sp.expand(P), rem

A2, B2 = a**2/4, -sp.Rational(9, 8)*b
A4 = -sp.Rational(63, 640)*a*b*(788*a**3 - 2457*b**2)
B4 = -sp.Rational(21, 320)*a**2*(308*a**3 - 5697*b**2)
P2, r2 = certificate(1, 1, 2, 3, A2, B2)
P4, r4 = certificate(2, 3, 5, 9, A4, B4)
assert r2 == 0 and r4 == 0
_, r4bad = certificate(2, 3, 5, 9, -sp.Rational(63, 640)*a*b*(788*a**3 - 2467*b**2), B4)
assert r4bad != 0

def lean_poly(expr):
    """K[X] text: sum of C (coef * a^i * b^j) * X^k."""
    terms = []
    for (k,), c in sorted(sp.Poly(expr, x).terms(), key=lambda t: -t[0][0]):
        cs = sp.sstr(sp.factor_terms(c)).replace('**', '^')
        xs = '' if k == 0 else (' * X' if k == 1 else f' * X ^ {k}')
        terms.append(f'C ({cs}){xs}')
    return '\n    + '.join(terms)

for n in range(1, 5):
    print(f'-- N{n}\n    ' + lean_poly(N[n]) + '\n')
print('-- P2\n    ' + lean_poly(P2) + '\n')
print('-- P4\n    ' + lean_poly(P4) + '\n')

# uniqueness multipliers
def uniqueness(p, e, D):
    al, be = sp.symbols('alpha beta')
    r = sp.symbols(f'r0:{D+1}')
    R = sum(r[i]*x**i for i in range(D+1))
    lhs = sp.Poly(sp.expand((al + be*x)*Q**p), x)
    rhs = sp.Poly(sp.expand(sp.diff(R, x)*Q - sp.Rational(e, 2)*R*Qp), x)
    E = [sp.expand(lhs.coeff_monomial(x**m) - rhs.coeff_monomial(x**m)) for m in range(D+3)]
    unknowns = list(r) + [al, be]
    M = sp.Matrix([[sp.diff(Em, u) for u in unknowns] for Em in E])
    det = sp.factor(M.det())
    return E, M, det, unknowns

for (p, e, D, name) in [(2, 3, 5, 'Z2'), (5, 9, 14, 'Z4')]:
    E, M, det, unk = uniqueness(p, e, D)
    print(f'-- {name}: det =', det)
    # left-null combination: solve lam^T M = det * e_alpha^T
    n = M.shape[0]
    for target in (len(unk)-2, len(unk)-1):
        rhs = sp.zeros(1, n); rhs[target] = det
        lam = sp.Matrix(1, n, sp.symbols(f'l0:{n}'))
        sol = sp.solve(list(lam*M - rhs), list(lam), dict=True)[0]
        lamv = [sp.factor(sol[s]) for s in lam]
        print(f'-- {name} multipliers for', unk[target])
        for m, l in enumerate(lamv):
            print(f'   h{m}: {sp.sstr(l).replace("**", "^")}')

# ---- extra Lean blocks -------------------------------------------------
print('-- dP2\n    ' + lean_poly(sp.diff(P2, x)) + '\n')
print('-- dP4\n    ' + lean_poly(sp.diff(P4, x)) + '\n')
al, be = sp.symbols('alpha beta')
print('-- lhsZ2\n    ' + lean_poly(sp.expand((al + be*x)*Q**2)) + '\n')
print('-- lhsZ4\n    ' + lean_poly(sp.expand((al + be*x)*Q**5)) + '\n')

def lin_comb(p, e, D, j):
    E, M, det, unk = uniqueness(p, e, D)
    kappa = sp.simplify(det/Delta**j)
    out = []
    n = M.shape[0]
    for target in (len(unk)-2, len(unk)-1):
        rhs = sp.zeros(1, n); rhs[target] = det
        lam = sp.Matrix(1, n, sp.symbols(f'l0:{n}'))
        sol = sp.solve(list(lam*M - rhs), list(lam), dict=True)[0]
        terms = []
        for m, s in enumerate(lam):
            l = sp.factor(sol[s]/kappa)
            if l != 0:
                terms.append(f'({sp.sstr(l).replace("**", "^")}) * h{m}')
        out.append('\n      + '.join(terms))
    return out

for (p, e, D, j, name) in [(2, 3, 5, 2, 'Z2'), (5, 9, 14, 5, 'Z4')]:
    la, lb = lin_comb(p, e, D, j)
    print(f'-- lincomb {name} alpha (goal: disc^{j} * alpha = 0)\n' + la + '\n')
    print(f'-- lincomb {name} beta (goal: disc^{j} * beta = 0)\n' + lb + '\n')
