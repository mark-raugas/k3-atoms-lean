module

public import Mathlib

/-!
# The exact residual of the evaluator's seed

Supports arXiv:2608.12191v4: Lemma `lem:ev-residual` of the evaluator (§`subsec:lg-census`), the
identity `x¹² r = F(u, t)` on which the Volterra bound of the seed, and hence every
computer-assisted result of the paper on the determinant, rests.

Setting: `Q = x³ + a x`, `u = a/x²`, `t = x⁻⁵`,
`g₂(u) = −(5u² + 6u + 21)/(32 (1+u)³)`,
`g₄(u) = −(1105u⁴ + 5340u³ + 9798u² + 924u + 13041)/(2048 (1+u)⁶)`,
`δ = t g₂(u) + t² g₄(u)`, `P = √Q (1 + δ)`, `ℓ = P′/P = Q′/(2Q) + δ′/(1+δ)`, and
`r = P² − Q − ℓ′/2 + ℓ²/4 = Q((1+δ)² − 1) − ℓ′/2 + ℓ²/4`.

Polynomials in `(u, t)` are integer coefficient lists (`ev2`); the Euler operator
`θ = x d/dx` acts on `p(a/x², x⁻⁵)` as the diagonal derivation `u^i t^j ↦ (−2i − 5j) u^i t^j`
(`ev2θ`), by the chain rule (`hasDerivAt_ev2`).

* `hasDerivAt_ev2`: `d/dx p(a/x², x⁻⁵) = (θp)(a/x², x⁻⁵)/x` for every coefficient list `p`;
* `delta_eq`: `D₀/A = t g₂(u) + t² g₄(u)`;
* `hasDerivAt_delta`: `δ′ = D₁/(x A (1+u))`;
* `ell_eventuallyEq`, `hasDerivAt_ell`: `ℓ = M/(2xK)` near `x`, and `ℓ′`;
* `hpoly`: the polynomial identity `t³ N = H²(H² − A²) + 2¹⁸ (1+u)⁹ t (M² − 4(θM·K − M·θK − M·K))`
  in `ℤ[u, t]` (by `ring`);
* `residual_identity`: **`x¹² r(x) = N(u,t)/(2²² (1+u)¹¹ H(u,t)²)`** for complex `x ≠ 0` with
  `1 + u ≠ 0` and `H ≠ 0`, with `δ′` and `ℓ′` the actual derivatives;
* `residual_limit`: `N(0,0)/(2²²·2048²) = 13844061/32768`;
* `logDeriv_P`, `riccati_residual`: `ℓ = P′/P` for `P = s(1+δ)`, `s² = Q`, and
  `ŷ″ = (P² − ℓ′/2 + ℓ²/4) ŷ` for `ŷ′ = −(ℓ/2 + P) ŷ` (Lemma R1).

The coefficient lists are those of the ancillary files of arXiv:2608.12191v4, where they are
recomputed with FLINT and compared with the data of the evaluator. For real `x > 0` the
derivatives are those of the restrictions, as
`δ` and `ℓ` are holomorphic near `x`.
-/

@[expose] public section

namespace K3Atoms.DetEvalResidual

open Finset Filter Topology

/-! ### Polynomials in `(u, t)` as coefficient lists -/

/-- Coefficient of `u^i t^j` in the list `p` (outer index: power of `t`). -/
def cf (p : List (List ℤ)) (i j : ℕ) : ℤ := (p.getD j []).getD i 0

/-- The value `∑ c_{ij} u^i t^j` of the coefficient list `p`. -/
noncomputable def ev2 {K : Type*} [Field K] (p : List (List ℤ)) (u t : K) : K :=
  ∑ j ∈ range p.length, ∑ i ∈ range (p.getD j []).length, (cf p i j : K) * u ^ i * t ^ j

/-- The value of `θp`, `θ = −2u ∂_u − 5t ∂_t`: `∑ (−2i − 5j) c_{ij} u^i t^j`. -/
noncomputable def ev2θ {K : Type*} [Field K] (p : List (List ℤ)) (u t : K) : K :=
  ∑ j ∈ range p.length, ∑ i ∈ range (p.getD j []).length,
    ((-2 * i - 5 * j : ℤ) : K) * (cf p i j : K) * u ^ i * t ^ j


/-! ### The chain rule for `θ` -/

/-- `u(y) = a/y²`. -/
noncomputable def U (a y : ℂ) : ℂ := a / y ^ 2

/-- `t(y) = y⁻⁵`. -/
noncomputable def T (y : ℂ) : ℂ := (y ^ 5)⁻¹

theorem hasDerivAt_U (a : ℂ) {x : ℂ} (hx : x ≠ 0) :
    HasDerivAt (U a) (-2 * U a x / x) x := by
  have h := ((hasDerivAt_pow 2 x).inv (pow_ne_zero 2 hx)).const_mul a
  have e : U a = fun y => a * (fun y => y ^ 2)⁻¹ y := by
    funext y; simp [U, div_eq_mul_inv]
  rw [e]
  refine h.congr_deriv ?_
  simp only [Pi.inv_apply]
  field_simp
  push_cast
  ring

theorem hasDerivAt_T {x : ℂ} (hx : x ≠ 0) : HasDerivAt T (-5 * T x / x) x := by
  have h := (hasDerivAt_pow 5 x).inv (pow_ne_zero 5 hx)
  have e : T = (fun y => y ^ 5)⁻¹ := by funext y; simp [T]
  rw [e]
  refine h.congr_deriv ?_
  simp only [Pi.inv_apply]
  field_simp
  push_cast
  ring

theorem natCast_mul_pow_pred (n : ℕ) (z : ℂ) : (n : ℂ) * z ^ (n - 1) * z = n * z ^ n := by
  cases n with
  | zero => simp
  | succ k => simp [pow_succ]; ring

/-- The monomial `c u^i t^j` along `u = a/y²`, `t = y⁻⁵`. -/
theorem hasDerivAt_monomial (a c : ℂ) (i j : ℕ) {x : ℂ} (hx : x ≠ 0) :
    HasDerivAt (fun y => c * U a y ^ i * T y ^ j)
      (((-2 * i - 5 * j : ℤ) : ℂ) * c * U a x ^ i * T x ^ j / x) x := by
  have hu := (hasDerivAt_U a hx).fun_pow i
  have ht := (hasDerivAt_T hx).fun_pow j
  have h := (hu.const_mul c).fun_mul ht
  refine h.congr_deriv ?_
  have e1 := natCast_mul_pow_pred i (U a x)
  have e2 := natCast_mul_pow_pred j (T x)
  generalize U a x = u at *
  generalize T x = t at *
  push_cast
  field_simp
  linear_combination (-(2 : ℂ) * c * t ^ j) * e1 + (-(5 : ℂ) * c * u ^ i) * e2

/-- **Chain rule for `θ`**: `d/dy p(a/y², y⁻⁵) = (θp)(a/y², y⁻⁵)/y`. -/
theorem hasDerivAt_ev2 (p : List (List ℤ)) (a : ℂ) {x : ℂ} (hx : x ≠ 0) :
    HasDerivAt (fun y => ev2 p (U a y) (T y)) (ev2θ p (U a x) (T x) / x) x := by
  unfold ev2 ev2θ
  rw [Finset.sum_div]
  apply HasDerivAt.fun_sum
  intro j _
  rw [Finset.sum_div]
  apply HasDerivAt.fun_sum
  intro i _
  exact hasDerivAt_monomial a _ i j hx

/-! ### The coefficient lists -/

/-- `D₀ = 2048 (1+u)⁶ δ`, the numerator of `δ = t g₂(u) + t² g₄(u)`. -/
def D0l : List (List ℤ) :=
  [[],
    [-1344, -4416, -5504, -3456, -1344, -320],
    [-13041, -924, -9798, -5340, -1105]]

/-- `A = 2048 (1+u)⁶`. -/
def Al : List (List ℤ) :=
  [[2048, 12288, 30720, 40960, 30720, 12288, 2048]]

/-- `H = A + D₀ = 2048 (1+u)⁶ (1 + δ)`. -/
def Hl : List (List ℤ) :=
  [[2048, 12288, 30720, 40960, 30720, 12288, 2048],
    [-1344, -4416, -5504, -3456, -1344, -320],
    [-13041, -924, -9798, -5340, -1105]]

/-- `D₁`, with `x δ′ = D₁ / (A (1+u))`. -/
def D1l : List (List ℤ) :=
  [[],
    [6720, 21504, 27456, 21504, 14016, 6144, 960],
    [130410, -14994, 137172, 105036, 41250, 6630]]

/-- `M = (3+u) H + 2 D₁`, with `x ℓ = M / (2K)`. -/
def Ml : List (List ℤ) :=
  [[6144, 38912, 104448, 153600, 133120, 67584, 18432, 2048],
    [9408, 28416, 33984, 27136, 20544, 9984, 1600],
    [221697, -45801, 244026, 184254, 73845, 12155]]

/-- `K = (1+u) H`. -/
def Kl : List (List ℤ) :=
  [[2048, 14336, 43008, 71680, 71680, 43008, 14336, 2048],
    [-1344, -5760, -9920, -8960, -4800, -1664, -320],
    [-13041, -13965, -10722, -15138, -6445, -1105]]

/-- `N`, the numerator of `x¹² r = N / (2²² (1+u)¹¹ H²)` (the file `residual_data.json`). -/
def Nl : List (List ℤ) :=
  [[7432473654853632, 109310468010541056, 757949151282462720, 3315547286368419840,
     10372423295428460544, 25062539868248211456, 49474719874608529408, 83096186143616532480,
     121402095435817943040, 154713973203635535872, 170184720733779787776, 159175519677708238848,
     124850484348033433600, 81201600204122357760, 43361638908703014912, 18809707469222182912,
     6534519061789802496, 1779102662881443840, 366484528887234560, 53763854076739584,
     5005357571112960, 222331666432000],
    [2724429595410432, 33470981741740032, 193215350496559104, 699740249005228032,
     1790786066278514688, 3453848556329238528, 5215937024464257024, 6322003208709341184,
     6293780234579738624, 5351892910495236096, 4172371267745218560, 3213188088675172352,
     2436624140212371456, 1666465228444925952, 938369710427209728, 410240935016792064,
     133884947579535360, 31355874496741376, 4967249592975360, 474814422712320, 20426365337600],
    [4361950461689856, 36775809414070272, 145262165422768128, 368838781377970176,
     686576947398967296, 965823252554317824, 991890259993165824, 763961456754425856,
     734339544566464512, 1308433727387860992, 2125741625607454720, 2392650908554493952,
     1871504933202690048, 1041998861734772736, 418005564754231296, 120952718179172352,
     25071118732492800, 3646715803729920, 343310421196800, 15188800307200],
    [-16325452480167936, -100500201206415360, -297435539254984704, -612772737926823936,
     -1036124323254042624, -1489046544959275008, -1821531128576016384, -1941369148591570944,
     -1829318917415141376, -1508006901641969664, -1079937478296502272, -672690513332404224,
     -357248728001085440, -154222185564733440, -51264010067312640, -12449119279513600,
     -2074479723724800, -213007282176000, -10302715904000],
    [11923175727703296, 41710543660267776, 84209571015607296, 148389724029496320,
     215317803098474496, 258043530076028928, 275129331479847936, 256306895733943296,
     206191781201963520, 145819827778669056, 89259400771955712, 46161037859005440,
     19558526381506560, 6542359856793600, 1644513402137600, 290748392064000, 32291324832000,
     1727017760000],
    [28923016120717761, 8197183312796016, 87793278419960568, 65890674698441040,
     119142238094891676, 123487670186521200, 116046671156691912, 103537396153032912,
     78433786659005766, 50641107166230480, 29237039172298440, 14267961705337200,
     5363922851891100, 1444662444498000, 261788687979000, 28819608870000, 1490902050625]]

/-- Unfolds `ev2`/`ev2θ` of an explicit list into a polynomial. -/
macro "ev2_simp" : tactic => `(tactic|
  (simp only [ev2, ev2θ, cf, D0l, Al, Hl, D1l, Ml, Kl, Nl, List.length_cons, List.length_nil,
    Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_zero, List.getD_cons_succ]
   push_cast))

section Alg

variable {K : Type*} [Field K] (u t : K)

theorem ev_A : ev2 Al u t = 2048 * (1 + u) ^ 6 := by ev2_simp; ring

theorem ev_H : ev2 Hl u t = ev2 Al u t + ev2 D0l u t := by ev2_simp; ring

theorem ev_K : ev2 Kl u t = (1 + u) * ev2 Hl u t := by ev2_simp; ring

theorem ev_M : ev2 Ml u t = (3 + u) * ev2 Hl u t + 2 * ev2 D1l u t := by ev2_simp; ring

/-- `D₁ A = (1+u)(θD₀·A − D₀·θA)`: `x δ′ = θδ = D₁/(A(1+u))`. -/
theorem ev_D1 : ev2 D1l u t * ev2 Al u t
    = (1 + u) * (ev2θ D0l u t * ev2 Al u t - ev2 D0l u t * ev2θ Al u t) := by
  ev2_simp; ring

/-- `D₀/A = t g₂(u) + t² g₄(u)`. -/
theorem delta_eq [CharZero K] (hu : 1 + u ≠ 0) :
    ev2 D0l u t / ev2 Al u t
      = t * (-(5 * u ^ 2 + 6 * u + 21) / (32 * (1 + u) ^ 3))
        + t ^ 2 * (-(1105 * u ^ 4 + 5340 * u ^ 3 + 9798 * u ^ 2 + 924 * u + 13041)
          / (2048 * (1 + u) ^ 6)) := by
  rw [ev_A]
  ev2_simp
  field_simp
  ring

/-- **The cleared identity** in `ℤ[u, t]`. -/
theorem hpoly :
    t ^ 3 * ev2 Nl u t = ev2 Hl u t ^ 2 * (ev2 Hl u t ^ 2 - ev2 Al u t ^ 2)
      + 2 ^ 18 * (1 + u) ^ 9 * t * (ev2 Ml u t ^ 2 - 4 * (ev2θ Ml u t * ev2 Kl u t
        - ev2 Ml u t * ev2θ Kl u t - ev2 Ml u t * ev2 Kl u t)) := by
  ev2_simp; ring

/-- `F(0, 0) = 13844061/32768`, the limit of `x¹² r` as `x → ∞`. -/
theorem residual_limit [CharZero K] :
    ev2 Nl (0 : K) 0 / (2 ^ 22 * (1 + 0) ^ 11 * ev2 Hl (0 : K) 0 ^ 2) = 13844061 / 32768 := by
  ev2_simp; norm_num

end Alg

/-! ### The analytic statement -/

/-- `δ(y) = D₀/A` at `u = a/y²`, `t = y⁻⁵`, i.e. `t g₂(u) + t² g₄(u)` (`delta_eq`). -/
noncomputable def δf (a y : ℂ) : ℂ := ev2 D0l (U a y) (T y) / ev2 Al (U a y) (T y)

/-- `ℓ = Q′/(2Q) + δ′/(1+δ)` with `δ′` the derivative. -/
noncomputable def ℓf (a y : ℂ) : ℂ :=
  (3 * y ^ 2 + a) / (2 * (y ^ 3 + a * y)) + deriv (δf a) y / (1 + δf a y)

theorem A_ne {a y : ℂ} (hu : 1 + U a y ≠ 0) : ev2 Al (U a y) (T y) ≠ 0 := by
  rw [ev_A]; exact mul_ne_zero (by norm_num) (pow_ne_zero 6 hu)

theorem hasDerivAt_delta (a : ℂ) {x : ℂ} (hx : x ≠ 0) (hu : 1 + U a x ≠ 0) :
    HasDerivAt (δf a)
      (ev2 D1l (U a x) (T x) / (x * ev2 Al (U a x) (T x) * (1 + U a x))) x := by
  have hA := A_ne (a := a) (y := x) hu
  have h := (hasDerivAt_ev2 D0l a hx).fun_div (hasDerivAt_ev2 Al a hx) hA
  have e := ev_D1 (U a x) (T x)
  unfold δf
  refine h.congr_deriv ?_
  generalize ev2 D1l (U a x) (T x) = D1 at *
  generalize ev2θ D0l (U a x) (T x) = tD0 at *
  generalize ev2θ Al (U a x) (T x) = tA at *
  generalize ev2 D0l (U a x) (T x) = D0 at *
  generalize ev2 Al (U a x) (T x) = A at *
  generalize U a x = u at *
  have e' : tD0 * A - D0 * tA = D1 * A / (1 + u) := by
    rw [eq_div_iff hu]; linear_combination (-1 : ℂ) * e
  rw [show (tD0 / x * A - D0 * (tA / x)) / A ^ 2 = (tD0 * A - D0 * tA) / (x * A ^ 2) by
    field_simp, e']
  field_simp

/-- The open conditions `y ≠ 0`, `1 + u ≠ 0`, `H ≠ 0` hold near `x`. -/
theorem eventually_good (a : ℂ) {x : ℂ} (hx : x ≠ 0) (hu : 1 + U a x ≠ 0)
    (hH : ev2 Hl (U a x) (T x) ≠ 0) :
    ∀ᶠ y in 𝓝 x, y ≠ 0 ∧ 1 + U a y ≠ 0 ∧ ev2 Hl (U a y) (T y) ≠ 0 := by
  have c1 : ∀ᶠ y in 𝓝 x, y ≠ 0 := continuousAt_id.eventually_ne hx
  have c2 : ∀ᶠ y in 𝓝 x, 1 + U a y ≠ 0 :=
    ((hasDerivAt_U a hx).continuousAt.const_add 1).eventually_ne hu
  have c3 : ∀ᶠ y in 𝓝 x, ev2 Hl (U a y) (T y) ≠ 0 :=
    (hasDerivAt_ev2 Hl a hx).continuousAt.eventually_ne hH
  filter_upwards [c1, c2, c3] with y h1 h2 h3 using ⟨h1, h2, h3⟩

/-- Near `x`, `ℓ = M/(2yK)`. -/
theorem ell_eventuallyEq (a : ℂ) {x : ℂ} (hx : x ≠ 0) (hu : 1 + U a x ≠ 0)
    (hH : ev2 Hl (U a x) (T x) ≠ 0) :
    ℓf a =ᶠ[𝓝 x] fun y => ev2 Ml (U a y) (T y) / (2 * y * ev2 Kl (U a y) (T y)) := by
  filter_upwards [eventually_good a hx hu hH] with y ⟨hy, huy, hHy⟩
  have hd : deriv (δf a) y = ev2 D1l (U a y) (T y) / (y * ev2 Al (U a y) (T y) * (1 + U a y)) :=
    (hasDerivAt_delta a hy huy).deriv
  have hA := A_ne (a := a) (y := y) huy
  have ha : a = U a y * y ^ 2 := by unfold U; field_simp
  unfold ℓf
  rw [hd, ev_M, ev_K]
  unfold δf
  have eH := ev_H (U a y) (T y)
  generalize ev2 Al (U a y) (T y) = A at *
  generalize ev2 D0l (U a y) (T y) = D0 at *
  generalize ev2 D1l (U a y) (T y) = D1 at *
  generalize ev2 Hl (U a y) (T y) = H at *
  generalize U a y = u at *
  subst ha
  have h1 : 1 + D0 / A = H / A := by rw [eH]; field_simp
  rw [h1]
  field_simp

/-- `ℓ′ = (θM·K − M·θK − M·K)/(2x²K²)`. -/
theorem hasDerivAt_ell (a : ℂ) {x : ℂ} (hx : x ≠ 0) (hu : 1 + U a x ≠ 0)
    (hH : ev2 Hl (U a x) (T x) ≠ 0) :
    HasDerivAt (ℓf a)
      ((ev2θ Ml (U a x) (T x) * ev2 Kl (U a x) (T x)
        - ev2 Ml (U a x) (T x) * ev2θ Kl (U a x) (T x)
        - ev2 Ml (U a x) (T x) * ev2 Kl (U a x) (T x))
        / (2 * x ^ 2 * ev2 Kl (U a x) (T x) ^ 2)) x := by
  have hK : ev2 Kl (U a x) (T x) ≠ 0 := by rw [ev_K]; exact mul_ne_zero hu hH
  have hden := ((hasDerivAt_id x).const_mul (2 : ℂ)).fun_mul (hasDerivAt_ev2 Kl a hx)
  have h := (hasDerivAt_ev2 Ml a hx).fun_div hden
    (by simp; exact ⟨hx, hK⟩)
  refine HasDerivAt.congr_of_eventuallyEq ?_ (ell_eventuallyEq a hx hu hH)
  simp only [id_eq] at h
  refine h.congr_deriv ?_
  field_simp
  ring

/-- **The residual identity** (`lem:ev-residual`): with `δ′`, `ℓ′` the actual derivatives,
`x¹² r(x) = N(u,t)/(2²² (1+u)¹¹ H(u,t)²)`, `u = a/x²`, `t = x⁻⁵`. -/
theorem residual_identity (a : ℂ) {x : ℂ} (hx : x ≠ 0) (hu : 1 + U a x ≠ 0)
    (hH : ev2 Hl (U a x) (T x) ≠ 0) :
    x ^ 12 * ((x ^ 3 + a * x) * (1 + δf a x) ^ 2 - (x ^ 3 + a * x)
        - deriv (ℓf a) x / 2 + ℓf a x ^ 2 / 4)
      = ev2 Nl (U a x) (T x) / (2 ^ 22 * (1 + U a x) ^ 11 * ev2 Hl (U a x) (T x) ^ 2) := by
  rw [(hasDerivAt_ell a hx hu hH).deriv, (ell_eventuallyEq a hx hu hH).eq_of_nhds]
  have hA := A_ne (a := a) (y := x) hu
  have ha : a = U a x * x ^ 2 := by unfold U; field_simp
  have ht : T x = (x ^ 5)⁻¹ := rfl
  have ht0 : T x ≠ 0 := by rw [ht]; exact inv_ne_zero (pow_ne_zero 5 hx)
  have eP := hpoly (U a x) (T x)
  have eA := ev_A (U a x) (T x)
  have eH := ev_H (U a x) (T x)
  have eK := ev_K (U a x) (T x)
  unfold δf
  have hN : ev2 Nl (U a x) (T x) = (ev2 Hl (U a x) (T x) ^ 2 * (ev2 Hl (U a x) (T x) ^ 2
      - ev2 Al (U a x) (T x) ^ 2) + 2 ^ 18 * (1 + U a x) ^ 9 * T x * (ev2 Ml (U a x) (T x) ^ 2
      - 4 * (ev2θ Ml (U a x) (T x) * ev2 Kl (U a x) (T x) - ev2 Ml (U a x) (T x)
      * ev2θ Kl (U a x) (T x) - ev2 Ml (U a x) (T x) * ev2 Kl (U a x) (T x)))) / T x ^ 3 := by
    rw [eq_div_iff (pow_ne_zero 3 ht0)]; linear_combination eP
  rw [hN, eK]
  have hD0 : ev2 D0l (U a x) (T x) = ev2 Hl (U a x) (T x) - ev2 Al (U a x) (T x) := by
    rw [eH]; ring
  rw [hD0]
  generalize ev2θ Ml (U a x) (T x) = tM
  generalize ev2θ Kl (U a x) (T x) = tK
  generalize ev2 Ml (U a x) (T x) = M
  rw [eA] at hA ⊢
  generalize ev2 Hl (U a x) (T x) = H at *
  rw [ht] at ht0 ⊢
  generalize U a x = u at *
  subst ha
  field_simp
  ring

/-! ### Lemma R1 -/

/-- `ℓ = P′/P` for `P = s(1 + δ)` with `s² = Q`: `P′/P = Q′/(2Q) + δ′/(1+δ)`. -/
theorem logDeriv_P {s s' δ δ' Q Q' : ℂ} (hs : s ≠ 0) (hd : 1 + δ ≠ 0) (hQ : s ^ 2 = Q)
    (hQ' : 2 * s * s' = Q') :
    (s' * (1 + δ) + s * δ') / (s * (1 + δ)) = Q' / (2 * Q) + δ' / (1 + δ) := by
  subst hQ hQ'
  field_simp

/-- Lemma R1: if `P′ = ℓP`, `ŷ′ = −(ℓ/2 + P)ŷ` and `ŷ″` is the derivative of the latter,
then `ŷ″ = (P² − ℓ′/2 + ℓ²/4) ŷ`. -/
theorem riccati_residual {P P' ℓ ℓ' y y' y'' : ℂ} (hP : P' = ℓ * P)
    (h1 : y' = -(ℓ / 2 + P) * y) (h2 : y'' = -(ℓ' / 2 + P') * y - (ℓ / 2 + P) * y') :
    y'' = (P ^ 2 - ℓ' / 2 + ℓ ^ 2 / 4) * y := by
  rw [h2, h1, hP]; ring

end K3Atoms.DetEvalResidual
