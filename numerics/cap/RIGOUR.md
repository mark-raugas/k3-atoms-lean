# Rigour notes for the certified evaluator of D

These notes state every analytic fact that `dcert.py` relies on, with proofs
or exact citations. Lemma numbers R1–R10 are the ones cited in the code.
Items marked **[Lean: algebra]** are identities or elementary inequalities
that could later be machine-checked; nothing here has been formalised yet.

## Setting and external input

- $y'' = Q\,y$ with $Q(x,a) = x^3 + a x$ (so $b = 0$, $\hbar = 1$),
  $\omega = e^{2\pi i/5}$, $E(x,a) = \tfrac25 x^{5/2} + a x^{1/2}$.
- $y_0(x,a)$ is Sibuya's subdominant solution and $y_k(x,a) = y_0(\omega^{-k}x, \omega^{-2k}a)$,
  as in the paper (§9 and Appendix C). $D(a) = W[y_0, y_2](a)$.
- **External input (S).** [Sibuya, Thm. 6.1], as quoted in eq. (C.1) of the
  paper: $y_0$ is entire in $(x,a)$, and for fixed $a$, as $x \to +\infty$,
  $y_0 = x^{-3/4}(1 + o(1))\,e^{-E}$ and $y_0' = -x^{3/4}(1 + o(1))\,e^{-E}$.
  This is the only analytic input from the literature; the paper's
  Theorem C.1 uses the same one. Olver's book is **not** used: R2 below
  is self-contained.
- **Ball arithmetic.** Arb (in FLINT 3.6, via python-flint 0.9.0) guarantees
  that every operation returns a ball (real) or a rectangle (complex)
  containing the exact result for every choice of inputs in the input balls
  [F. Johansson, *Arb: efficient arbitrary-precision midpoint-radius interval
  arithmetic*, IEEE Trans. Comput. 66 (2017) 1281–1292]. Square roots are only
  taken of balls with positive real part (asserted), where the principal branch
  is continuous. That property is all the code uses.

## R1. Exact residual

**Lemma R1.** Let $P$ be $C^2$ and nonvanishing on an interval $I$, $\Phi' = P$,
$\hat y = P^{-1/2}e^{-\Phi}$ and $\hat y_2 = P^{-1/2}e^{\Phi}$ (the same branch of
$P^{-1/2}$). Put $\ell = P'/P$. Then
$$\frac{\hat y''}{\hat y} = \frac{\hat y_2''}{\hat y_2} = P^2 - \frac{\ell'}{2} + \frac{\ell^2}{4},
\qquad W[\hat y, \hat y_2] = 2 .$$
So $\hat y$ and $\hat y_2$ solve $z'' = (Q + r)z$ with
$r = P^2 - Q - \ell'/2 + \ell^2/4$.
If $P = \sqrt{Q}\,(1 + \delta)$, then $\ell = Q'/(2Q) + \delta'/(1 + \delta)$, and $r$ is a
rational function of $(x, a)$ whenever $\delta$ is.

*Proof.* $(\log\hat y)' = -\ell/2 - P$. Hence
$\hat y''/\hat y = (\ell/2 + P)^2 - \ell'/2 - P' = P^2 + \ell^2/4 - \ell'/2$, since
$P' = \ell P$. The same computation applies to $\hat y_2$ (with $-P$). Finally
$\hat y\hat y_2' - \hat y'\hat y_2 = \hat y\hat y_2\,(2P) = 2$. ∎ **[Lean: algebra]**
(a field identity in $P, P', P''$, once $P \ne 0$).

**Choice of δ (affects only the size of r, never rigour).**
$\delta_2 = Q''/(8Q^2) - 5Q'^2/(32Q^3)$ (WKB through $s_2$) and
$\delta_4 = -\delta_2^2/2 + (\delta_2'' - \tfrac{Q'}{2Q}\delta_2')/(4Q)$ (through $s_4$).
With $u = a/x^2$ and $t = x^{-5}$, $\delta = t\,g_2(u) + t^2 g_4(u)$, where
$$g_2 = -\frac{5u^2 + 6u + 21}{32(1+u)^3},\qquad
g_4 = -\frac{1105u^4 + 5340u^3 + 9798u^2 + 924u + 13041}{2048(1+u)^6},$$
and $x^k r = F(u, t)$ is a ratio of integer polynomials, with $k = 7$ for $s_2$ and
$k = 12$ for $s_4$. Its limit is $F(0, 0) = 13041/1024$, resp. $13844061/32768$.
The code derives $g_j$, $g_j'$ and $F$ with SymPy (exact rational arithmetic).
It checks the factorisation of the denominator of $F$ by re-expansion. It also
checks $x^k r$, $\delta$ and $\delta'$, computed from the stored data, against the
uncancelled definitions at three rational points in exact arithmetic.
**[Lean: algebra]** The identity "$x^k r = F(u,t)$" is a polynomial identity
after clearing denominators.

## R2. Volterra lemma (replaces Olver's theorem)

**Lemma R2.** Let $R > 0$, and let $P \in C^2([R, \infty))$ with $P \ne 0$ and
$\operatorname{Re} P \ge 0$ on $[R, \infty)$. Let $r$ be as in R1, with
$V(x) := \int_x^\infty |r(t)/P(t)|\,dt < \infty$, and let $\Phi' = P$. Then
$y'' = Qy$ has a solution $y = \hat y\,(1 + \varepsilon)$ on $[R, \infty)$ with
$$|\varepsilon(x)| \le e^{V(x)} - 1,\qquad |\varepsilon'(x)| \le |P(x)|\,\bigl(e^{V(x)} - 1\bigr)\qquad (x \ge R).$$

*Proof.* Put $G(x,t) = \tfrac12[\hat y(x)\hat y_2(t) - \hat y_2(x)\hat y(t)]$. By R1,
$z(x) = \int_x^\infty G(x,t)f(t)\,dt$ solves $z'' - (Q + r)z = f$ whenever the integral
converges suitably: differentiate twice and use $W = 2$. So $y$ solves $y'' = Qy$
if $y = \hat y - \int_x^\infty G(x,t)\,r(t)\,y(t)\,dt$. With $y = \hat y(1 + \varepsilon)$,
and using $\hat y\hat y_2 = 1/P$ and $\hat y_2(x)\hat y(t)^2/\hat y(x) = e^{-2(\Phi(t) - \Phi(x))}/P(t)$,
this is
$$\varepsilon(x) = -\frac12\int_x^\infty \bigl(1 - e^{-2(\Phi(t) - \Phi(x))}\bigr)\,\frac{r(t)}{P(t)}\,\bigl(1 + \varepsilon(t)\bigr)\,dt .$$
For $t \ge x$, $\operatorname{Re}(\Phi(t) - \Phi(x)) = \int_x^t \operatorname{Re}P \ge 0$, so the kernel
$\tfrac12|1 - e^{-2(\cdot)}|$ is at most 1.

Picard iteration from $\varepsilon_0 = 0$ gives
$|\varepsilon_{n+1} - \varepsilon_n|(x) \le V(x)^{n+1}/(n+1)!$, by induction, since
$\int_x^\infty |r/P|\,V^n/n!\,dt = V(x)^{n+1}/(n+1)!$. So the iterates converge
uniformly to a solution with $|\varepsilon| \le e^V - 1$. Differentiating under the
integral (the boundary term vanishes),
$\varepsilon'(x) = P(x)\int_x^\infty e^{-2(\Phi(t)-\Phi(x))}(r/P)(1+\varepsilon)\,dt$. Hence
$|\varepsilon'(x)| \le |P(x)|\int_x^\infty |r/P|\,e^{V(t)}\,dt = |P(x)|(e^{V(x)} - 1)$. ∎

This is the argument of Step 3 of Theorem C.1 in the paper, on the
real half-line instead of in the Liouville variable. It is analysis, not
algebra: a Lean candidate only with real effort (improper integrals, Picard).

**Lemma R2′ (identification).** If, moreover, $x^{3/4}P^{-1/2} \to 1$,
$\Phi - E \to 0$ and $\ell \to 0$ as $x \to \infty$, then $y = y_0$.

*Proof.* Since $V(x) \to 0$, we have $\varepsilon \to 0$. Also
$|y'| \le |\hat y|\,(|\ell/2 + P|\,e^{V} + |P|(e^V - 1))$. So $y, y' \to 0$, and the
same holds for $y_0$ by (S). Hence the constant $W[y, y_0]$ is $0$, and $y = c\,y_0$.
Then $c = \lim y/y_0 = \lim \hat y\,e^{E}x^{3/4} = 1$. ∎

In the code, $\Phi = E - J$ with $J(x) = \int_x^\infty (P - E')\,dt \to 0$, and the branch
of $P^{-1/2}$ is principal ($\operatorname{Re}P > 0$), so $x^{3/4}P^{-1/2} \to 1$.

## R3. Computable enclosures for the seed

Let $q$ be a short dyadic with $q \ge \sup|a|/R^2$ over the parameter ball
(the code asserts $\sqrt2\,q < 1/4$).

**(a) Bound for V; Re P > 0.** For $x \ge R$ we have $u = a/x^2 \in \{|u| \le q\}$ and
$t = x^{-5} \in [0, R^{-5}]$. Put $\Pi(u,t) = x^{-3/2}P = \sqrt{1+u}\,(1 + t g_2(u) + t^2 g_4(u))$.
If, on $\{|u|\le q\}\times[0, R^{-5}]$, $|F| \le C$, $\operatorname{Re}\Pi > 0$ and $|\Pi| \ge c > 0$, then
$\operatorname{Re}P > 0$ on $[R, \infty)$ (the hypothesis of R2), and
$$V(R) \le \frac{C}{c}\int_R^\infty x^{-k-3/2}\,dx = \frac{C}{c}\,\frac{R^{-k-1/2}}{k + 1/2},\qquad
\eta := e^{V(R)} - 1 .$$
The code **asserts** $\operatorname{Re}\Pi > 0$ and $|\Pi| \ge c > 0$, and $F$'s denominator
bounded away from 0, on 16 sub-boxes that cover $[-q, q]^2$, and fails loudly
otherwise.

Enclosure of $C$, needed because $F$ is a cancelled residual: evaluating its
uncancelled parts would lose about $R^{10}$. Write
$F = N/(\kappa\prod_i H_i^{e_i})$ with $N = \sum_j t^j n_j(u)$ and
$H_i = \sum_j t^j h_{ij}(u)$ (exact factorisation over ℚ). For a polynomial $p$ with
Taylor coefficients $b_m$ at the centre $u_c$ of a sub-box contained in
$\{|u - u_c| \le \rho\}$:
$$\sup_{|w|\le\rho}|p(u_c + w)| \le \sum_m |b_m|\rho^m,\qquad
\inf_{|w|\le\rho}|p(u_c + w)| \ge |b_0| - \sum_{m\ge1}|b_m|\rho^m .$$
Then $|N| \le \sum_j R^{-5j}\sup|n_j|$ and $|H_i| \ge \inf|h_{i0}| - \sum_{j\ge1}R^{-5j}\sup|h_{ij}|$
(asserted $> 0$). **[Lean: algebra]** (triangle inequality).

**(b) The phase integral J.**
$P - E' = x^{3/2}\bigl[(1+u)^{1/2} - 1 - u/2\bigr] + \sum_j x^{3/2 - 5j}S_j(u)$, where
$S_j = \sqrt{1+u}\,g_j(u) = \sum_k s_{j,k}u^k$. For $q < 1/2$ the series converge
uniformly on $[R, \infty)$, so they may be integrated term by term:
$$J(R) = \sum_{k\ge2}\binom{1/2}{k}\frac{a^k R^{5/2-2k}}{2k - 5/2} + \sum_j\sum_{k\ge0} s_{j,k}\,\frac{a^k R^{5/2-5j-2k}}{2k + 5j - 5/2}.$$
Truncate after $k = K$ (here $K = 80$). Using $|\binom{1/2}{k}| \le 1$, denominators $\ge 1$,
and Cauchy's estimate $|s_{j,k}| \le M_j 2^k$ with $M_j \ge \sup_{|u|\le 1/2}|S_j|$, the
tails are at most
$$R^{5/2}\frac{q^{K+1}}{1-q} \quad\text{and}\quad M_j\,R^{5/2-5j}\,\frac{(2q)^{K+1}}{1-2q}.$$
$M_j$ is enclosed on 64 sub-boxes of $[-\tfrac12, \tfrac12]^2$ as
$|1+u|^{1/2}\,|{\rm num}_j(u)| / (c_j\,|1+u|^{m_j})$, with magnitudes and not rectangular
powers. By the maximum principle, the box bound covers the disc.
**[Lean: algebra]** (geometric tails).

**(c) Seed values.** At $x = R$:
$y_0(R) = \hat y(R)(1 + \varepsilon)$ and $y_0'(R) = \hat y'(R)(1 + \varepsilon) + \hat y(R)\varepsilon'(R)$,
with $\hat y'/\hat y = -\ell/2 - P$, $|\varepsilon| \le \eta$ and $|\varepsilon'| \le |P(R)|\,\eta$.
Here $\delta(R)$ and $\delta'(R) = \sum_j R^{-5j-1}(-5j\,g_j - 2u\,g_j')$ are evaluated from
the exact $g_j$, $g_j'$.

## R4. a-jets of the seed (Cauchy)

Let $X$ be the parameter ball and $X_\rho = X + [-\rho, \rho]^2$ (here $\rho = 4$). Then
$X_\rho$ contains the closed disc of radius $\rho$ about every point of $X$. Suppose
R3(a) holds on $X_\rho$, with bound $\eta_\rho$. Then, for $a \in X$ and $m \ge 1$,
$$\frac{|\partial_a^m\varepsilon(R,a)|}{m!} \le \frac{\eta_\rho}{\rho^m},\qquad
\frac{|\partial_a^m\varepsilon'(R,a)|}{m!} \le \frac{\sup_{X_\rho}|P(R,\cdot)|\,\eta_\rho}{\rho^m},$$
and the J tails obey the same bound with their $X_\rho$ values.

*Proof.* $\varepsilon(R, \cdot) = y_0(R, \cdot)/\hat y(R, \cdot) - 1$, and
$\varepsilon'(R, \cdot) = \partial_x(y_0/\hat y)(R, \cdot)$. Both are holomorphic near
$X_\rho$: $y_0$ is entire in $a$ by (S), and $\hat y(R, \cdot)$ is holomorphic and
nonvanishing for $q < 1/4$. By R2 they are bounded there by $\eta_\rho$, resp.
$\sup|P|\,\eta_\rho$. Now apply Cauchy's estimate. The J tails are power series in
$a$ with radius $\ge R^2/2$. ∎

$\sup_{X_\rho}|P(R, \cdot)|$ is a ball evaluation of $R^{3/2}\,\Pi(a/R^2, R^{-5})$ on
$X_\rho$ (caveat 3 of the PoC, fixed). For a parameter jet $b_0 + b_1 t$ (with
$b_1 = 1$ or $\omega$), the $t$-coefficients carry an extra factor $|b_1|^m$.

## R5. Window-5 Taylor tail, for jets

Let $A = \mathbb{C}[t]/(t^{m+1})$ with $\|f\| = \sum_j |f_j|$. This norm is submultiplicative,
since truncation only drops terms. Let $y_k \in A$ satisfy
$(k+2)(k+1)\,y_{k+2} = q_0 y_k + q_1 y_{k-1} + q_2 y_{k-2} + y_{k-3}$ (with $y_{<0} = 0$).
These are the Taylor coefficients at $x = c$ of $y'' = (q_0 + q_1h + q_2h^2 + h^3)y$,
where $q_0 = c^3 + ac$, $q_1 = 3c^2 + a$, $q_2 = 3c$.

**Lemma R5.** Let $\rho > 0$, $T_k = \|y_k\|\rho^k$,
$\hat Q \ge \|q_0\| + \|q_1\|\rho + \|q_2\|\rho^2 + \rho^3$,
$\theta = \rho^2\hat Q/((N+1)(N+2)) < 1$ and $M \ge \max_{N-3 \le k \le N+1} T_k$. Then
$T_n \le M\,\theta^{\lfloor (n-N-2)/5\rfloor + 1}$ for $n \ge N+2$. Hence
$$\sum_{n\ge N+2} T_n \le \frac{5M\theta}{1-\theta},\qquad
\sum_{n\ge N+2} n\,T_n \le \frac{5(N+4)M\theta}{1-\theta} + \frac{25M\theta^2}{(1-\theta)^2}.$$
So every jet coefficient of $y(c - \rho) - \sum_{k\le N+1} y_k(-\rho)^k$ is at most the first
sum, and that of $y'(c-\rho) - \sum_{k \le N+1} k\,y_k(-\rho)^{k-1}$ is at most $1/\rho$ times the
second.

*Proof.* $T_{k+2} \le \theta_k \max(T_k, \dots, T_{k-3})$ with
$\theta_k = \rho^2\hat Q/((k+2)(k+1)) \le \theta$ for $k \ge N$. For $N+2 \le n \le N+6$ the
window $n-5..n-2$ lies in $[N-3, N+4]$, so $T_n \le \theta M$ (successively). For
$n \ge N+7$ the window lies in $[N+2, n-2]$, where the exponents are
$\ge \lfloor (n-N-2)/5\rfloor$; induct. Then sum in blocks of five: block $j \ge 1$ has
$\sum n \le 5(N+4) + 25(j-1)$. The Taylor series converges because $y$ is entire in
$x$. ∎ **[Lean: algebra]** (an inequality induction plus geometric sums).

The code requires $\theta < 1/2$. It uses exact dyadic steps, so every
expansion point is an exact number (asserted), and takes $M$ and $\hat Q$ from
the upper ends of the coefficient balls. The proof of concept took the window
maximum over the jet components separately. Since the norm is their sum, that
$M$ could be up to 2× too small for first-order jets; this is fixed.

## R6. Change of coordinates and phase stripping

For invertible $T_j$ and nonzero scalars $e_j$:
$(y, y')(0)^{\mathsf T} = T_n D_n^{-1}\bigl(\prod_j \tilde G_j\bigr)D_0 T_0^{-1}(y, y')(R)^{\mathsf T}$.
Here $\tilde G_j = D_{j+1}T_{j+1}^{-1}\Phi_j T_j D_j^{-1}$, $\Phi_j$ is the exact one-step transfer
matrix, and $D_j = \mathrm{diag}(e^{-i\theta_0^{(j)}}, e^{-i\theta_1^{(j)}})$. This is an exact
identity. The computed balls contain $T^{-1}$ and $e^{\pm i\theta}$ exactly, so the
computed product is an enclosure. The choice of $T$ (WKB columns $(1, \mp k_c)$
at a float point value $k_c \approx \sqrt{Q(c)}$) and of the phases (float midpoints)
affects only the radii. **[Lean: algebra]**

## R7. D and W from y₀(0, ·)

$y_2(x,a) = y_0(\omega^{-2}x, \omega^{-4}a)$ and $\omega^{-4} = \omega$ give
$$D(a) = y_0(0,a)\,\omega^{-2}y_0'(0,\omega a) - y_0'(0,a)\,y_0(0,\omega a),$$
$$W[y_0,y_1](a) = y_0(0,a)\,\omega^{-1}y_0'(0,\omega^{-2}a) - y_0'(0,a)\,y_0(0,\omega^{-2}a).$$
For jets, $y_0(\cdot, \omega(a + t))$ is computed with the parameter jet
$\omega a + \omega t$ (chain rule). **[Lean: algebra]**

## R8. Krawczyk test (one complex variable)

**Lemma R8.** Let $f$ be holomorphic near a closed box $X \subset \mathbb{C}$. Let $c \in X$,
$Y \ne 0$, and let $F'$ be a box with $f'(X) \subset F'$. Let $K$ be a box containing
$\{c - Yf(c) + (1 - Ym)(x - c) : m \in F', x \in X\}$. If $K \subset \operatorname{int}X$,
then $f$ has exactly one zero in $X$; it is simple and lies in $K$.

*Proof.* Put $g(x) = x - Yf(x)$. For $x \in X$,
$f(x) - f(c) = \bar m\,(x - c)$ with $\bar m = \int_0^1 f'(c + s(x-c))\,ds$. This lies in
the closed convex box $F'$. So $g(x) = c - Yf(c) + (1 - Y\bar m)(x - c) \in K$. Thus $g$ maps
the compact convex set $X$ into itself, and by Brouwer's theorem it has a fixed
point, which is a zero of $f$. Suppose there were two zeros $x_1 \ne x_2$, or a zero
$x_1$ with $f'(x_1) = 0$. Then some $m \in F'$ is $0$ (the mean of $f'$ over
$[x_1, x_2]$, resp. $f'(x_1)$). Then $K \supset c - Yf(c) + (X - c)$, a translate of
$X$, which cannot lie in $\operatorname{int}X$. ∎

Ball arithmetic gives such a $K$ by inclusion isotonicity. Here $F'$ is the
$t$-coefficient of the jet of $D$ evaluated on the ball $X$, and $f(c)$ is
replaced by its enclosure. This is analysis, not pure algebra: it needs
Brouwer in dimension 2.

## R9. Argument increment on an arc (for the census; not used by the Maslov bound)

Let $f$ be holomorphic and zero-free near an arc $\gamma$ from $z_0$ to $z_1$. If a
closed convex set $B \not\ni 0$ (a box) contains $f(\gamma)$, then the continuous change
of $\arg f$ along $\gamma$ equals $\operatorname{Arg}(f(z_1)/f(z_0)) \in (-\pi, \pi)$.

*Proof.* A line through 0 separates 0 from $B$. On the open half-plane containing $B$,
a continuous branch of $\arg$ takes values in an open interval of length $\pi$, and
the difference of two such values is the principal argument of the ratio. ∎

Summing over a closed chain of arcs gives the winding number, and the argument
principle gives the zero count. **[Lean: algebra]** modulo the standard
complex-analysis facts.

## R10. The Maslov sum

For each ball containing $a_n$, `maslov_eval.py` certifies $|a| > r_{\rm dec} = 8.282\ldots$.
There all nine terms $c_k|a|^{5/4 - 5k/2}$ decrease strictly, so the paper's
rule (sum to the smallest available term) keeps $Z_0, \dots, Z_{16}$, a fixed finite sum with exact
$c_k$ (`k2k_gamma2.py`). $\mu_n - \tfrac12$ is then a ball expression in $|a|$. No
remainder of the asymptotic series enters the statement.

## Trusted components, and what is not rigorous

- Trusted: (S) Sibuya's theorem; the correctness of Arb/FLINT. The exact WKB
  residual $F$ that the evaluator derives with SymPy (cancel, factor) is checked
  independently by `../certchain/residual_identity.py` (exact polynomial
  arithmetic in FLINT; Lemma C.34 of the paper), so SymPy is not a trusted
  component. The rationals $r_k$ in $K_{2k}$ are proved in the Lean
  (`QuantumPeriodsHigher`, `SliceBetaPeriods`) and entered as exact rationals.
- Implementation: python-flint truncates series arithmetic at `ctx.cap` terms
  (default 10), whatever length the operands carry. The code raises the cap
  where it needs longer series and checks every truncated length it relies on
  (fix F1, `README.md`). All checks use `require`, not `assert`.
- Non-rigorous code only chooses: the seed point $R$, the step sizes and Taylor
  order, the WKB points $k_c$, the phases, the Newton iterates and the Krawczyk
  radius. A bad choice can only make an assertion or a Krawczyk test fail.
- Not covered by these lemmas: the **label** $n$ of a certified zero. A
  certificate shows that exactly one zero lies in a small disc near the
  Bohr–Sommerfeld prediction. That this zero is the $(n+1)$-st of the family
  (no zeros missed) is the census (Theorem C.38).
