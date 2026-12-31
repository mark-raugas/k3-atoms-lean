module

public import Mathlib
public import K3Atoms.DetStokesOffSlice

/-!
# The three-state chamber, the wall and the pentagon: the exact and combinatorial parts

Supports the companion paper on the cubic oscillator (in preparation): the `A₂` Stokes data of
the spectral determinant of the cubic oscillator outside the two-state chamber: the three-state
chamber (the three-state window lemma, the three-state covering lemma, the three-state Stokes
theorem, the three-state chamber corollary), the wall (the wall theorem) and the pentagon across
the wall (the pentagon theorem). Everything here is exact: field identities for the
Delabaere–Dillinger–Pham (DDP) automorphisms and the cluster variables, lattice arithmetic for
the charges, and ordering/counting statements for the phases. The window asymptotics, the Borel
sums and the identification of the WKB triangulations are analytic and are not formalized; the
analytic inputs of the sectorial gluing lemma appear as hypotheses in
`K3Atoms.DetThreeStateAtlas`.

Conventions are those of `K3Atoms.DetStokesOffSlice`: a point of the torus is
`p = (e^{𝒱(γ₋)}, e^{𝒱(γ₊)}) ∈ K × K`, the class `mγ₋ + nγ₊` is `(m, n) ∈ ℤ²`, `chi γ p` is the
character, `pair` the pairing with `⟨γ₋, γ₊⟩ = −1`, and `ddp γ` is the automorphism
`e^{𝒱_μ} ↦ e^{𝒱_μ}(1 + e^{−𝒱_γ})^{⟨μ,γ⟩}` of the ray of the active class `γ` (`Ω(γ) = 1`).

## Main results

* P1 (DDP algebra): `pair` is bilinear and antisymmetric (`pair_add_left`, …, `pair_antisymm`);
  `chi_add`, `chi_neg`, `chi_zsmul`; `chi_ddp` (the action of `ddp γ` on every character);
  `eq_of_chi` (a point is determined by the characters of a basis with `⟨a, b⟩ = 1`).
* P2 (the pentagon): `ddp_pentagon_general`: for every `a, b ∈ ℤ²` with `⟨a, b⟩ = 1`,
  `ddp b ∘ ddp a = ddp a ∘ ddp (a + b) ∘ ddp b`, off explicit denominators; in the companion paper's
  conventions (`a = −γ₋`, `b = γ₊`) `two_state_path`, `three_state_path`: both compositions are
  the wall map `wallS (x, y) = (xy/(1 + x + y), y/(1 + x))`; `ddp_pentagon_other_wall`
  (`a = γ₊`, `b = γ₋`, the wall `A − B = 2π`, bound class `γ₊ + γ₋`).
* P3 (the five-periodic recursion): `TSys` (`Y_{n−1}Y_{n+1} = 1 + Y_n`, no zeros),
  `TSys.add_five` (period `5`), `TSys.congr`, the four jump identities `TSys.jump_*` of
  the three-state Stokes theorem (G2), the five chamber formulas `TSys.chamber_*` of the
  three-state chamber corollary (b),
  the cluster variables `Y_k = f_{3k}` (`three_mul_eq_neg_two_mul`), and `TSys.pentagon_cluster`
  (`f_m = Y_{k+2m}` solves `f_n f_{n+1} = 1 + f_{n+3}` on `ℤ/5`, with
  `Y_k, …, Y_{k+4} = f₀, f₃, f₁, f₄, f₂`).
* P4 (the charge lattice): `ThreeStateData` (phases `ψ`, classes `c` with `ψ_{n+3} = ψ_n + π`,
  `c_{n+3} = −c_n`, `ψ₁ < ψ₂ < ψ₃ < ψ₁ + π`, `c₂ = c₁ + c₃`, `⟨c₃, c₁⟩ = 1`) with
  `c_add_two`, `c_sub_add_add`, `pair_succ`, `pair_add_one` … `pair_add_five` (the values
  `−1, −1, 0, 1, 1`), `c_add_six`, `c_eq_iff` (`c_i = c_j ↔ i ≡ j mod 6`: six distinct classes),
  `c_ne_zero`, `six_classes`; the two instances `stdData` (`c₁ = γ₊`, `c₂ = γ₊ − γ₋`, `c₃ = −γ₋`, phases
  `(2n − 1)π/6` of the point `(0, 1)`) and `otherClasses` (`γ₋`, `γ₊ + γ₋`, `γ₊`), with the six
  classes listed (`stdClasses_eq`, `otherClasses_eq`).
* P5 (the rays): `ψ_strictMono`, `ψ_add_int_mul_three`, `ψ_add_fifteen`; `rays_in_period`
  (for every `φ₀` the rays in `[φ₀, φ₀ + 5π)` are `ψ_m, …, ψ_{m+14}` for some `m`: fifteen, in
  increasing order); `cluster_count` (each residue mod `5`, i.e. each of the five clusters and
  each type of chamber formula, occurs three times among fifteen consecutive chambers: six
  single-term, six two-term, three three-term chambers); the windows: `window_edge` (`ψ_{n+1} + π/2 = ψ_{n+4} − π/2`),
  `windows_disjoint`, `windows_cover` (the sectors `(ψ_{n−1} − π/2, ψ_{n+1} + π/2)`, `n ≡ 0 mod 5`,
  tile the line); `glue_gaps` (the four singular directions of the series of `c_m` have gaps
  `< π` summing to `2π`).
* P6 (the jumps with `Ω = 1`): `ThreeStateModel` (data and a `T`-system `Y`), the Voros
  monomials `voros k μ = Y_k^p Y_{k+1}^q` for `μ = p c_k + q c_{k+1}` (the Voros symbols in cluster variables),
  `voros_self`, `voros_succ`, `voros_add`, `voros_neg`, and `voros_jump`: across `ψ_{k+1}`
  every monomial jumps by `(1 + 1/Y_{k+1})^{⟨μ, c_{k+1}⟩}` (the three-state chamber corollary (a)),
  `voros_active` (the active class does not jump), `ddp_cluster` (in the basis `(c_k, c_{k+1})`
  the jump is `ddp (0, 1)`), `glue_jumps` (the four jump identities with the Stokes constants
  `⟨c_m, c_k⟩`), and `ThreeStateClasses.exists_index` (each of the six classes is the active
  class of one ray among any six consecutive rays).
* P7 (the pentagon across the wall): for `f : ZMod 5 → K` with `f_n f_{n+1} = 1 + f_{n+3}`:
  `wall_f2`, `wall_f4`, `wall_f1`, `wallS_cluster` (`𝔖(f₀, f₃) = (1/f₄, 1/f₂)`), the two-state
  steps `two_state_step₁`, `two_state_step₂` (`(f₀, f₃) → (f₂, f₀) → (f₄, f₂)`), the three-state
  steps `three_state_step₁`–`three_state_step₃` (`(f₀, f₃) → (f₃, f₁) → (f₁, f₄) → (f₄, f₂)`),
  the wall jump `wallS_eq_jump`, `wallS_eq_jump'`, the failure of the naive sum
  `naive_sum_ne` (the extra term `e^{−𝒱(2γ₊ − γ₋)}`), `ddp_plus_sub_minus`, and `pentagon_arcs`
  (the two paths are the two arcs of the 5-cycle of clusters).
* P8 (triangulations of the pentagon): `tri n = {e(3n, 3n+2), e(3n, 3n+3)}`, `e02_mem_tri`,
  `tri_flip`, `tri_add_three`, `diagonal_iff`, `Cross` and `triangulations_eq` (the five
  triangulations are the `tri n`), `tri_neg_invariant` (only `tri 0 = {e₀₂, e₀₃}` is invariant
  under `k ↦ −k`).

## What is not formalized

The window asymptotics (the three-state covering lemma), the WKB triangulations (Bridgeland–Smith), the Borel
sums and lateral sums and the continuation of the Borel transforms. In P6 the identification of
`voros k μ` with the Borel-summed Voros symbols is the formula of the companion paper for the Voros symbols in
cluster variables and is the
definition here.
-/

@[expose] public section

open Finset
open scoped Real

namespace K3Atoms.DetThreeState

open K3Atoms.DetTSystem.StokesB

/-! ### P1. The DDP algebra -/

section DDP

variable {K : Type*} [Field K]

theorem pair_add_left (γ γ' μ : ℤ × ℤ) : pair (γ + γ') μ = pair γ μ + pair γ' μ := by
  simp only [pair, Prod.fst_add, Prod.snd_add]; ring

theorem pair_add_right (γ μ μ' : ℤ × ℤ) : pair γ (μ + μ') = pair γ μ + pair γ μ' := by
  simp only [pair, Prod.fst_add, Prod.snd_add]; ring

theorem pair_neg_left (γ μ : ℤ × ℤ) : pair (-γ) μ = -pair γ μ := by
  simp only [pair, Prod.fst_neg, Prod.snd_neg]; ring

theorem pair_neg_right (γ μ : ℤ × ℤ) : pair γ (-μ) = -pair γ μ := by
  simp only [pair, Prod.fst_neg, Prod.snd_neg]; ring

theorem pair_sub_left (γ γ' μ : ℤ × ℤ) : pair (γ - γ') μ = pair γ μ - pair γ' μ := by
  simp only [pair, Prod.fst_sub, Prod.snd_sub]; ring

theorem pair_sub_right (γ μ μ' : ℤ × ℤ) : pair γ (μ - μ') = pair γ μ - pair γ μ' := by
  simp only [pair, Prod.fst_sub, Prod.snd_sub]; ring

theorem pair_antisymm (γ μ : ℤ × ℤ) : pair μ γ = -pair γ μ := by
  simp only [pair]; ring

/-- A point with non-zero coordinates (a point of the torus `(K^×)²`). -/
def Torus (p : K × K) : Prop := p.1 ≠ 0 ∧ p.2 ≠ 0

theorem chi_ne_zero {p : K × K} (hp : Torus p) (γ : ℤ × ℤ) : chi γ p ≠ 0 :=
  mul_ne_zero (zpow_ne_zero _ hp.1) (zpow_ne_zero _ hp.2)

/-- The character is a homomorphism `ℤ² → K^×`. -/
theorem chi_add {p : K × K} (hp : Torus p) (γ μ : ℤ × ℤ) :
    chi (γ + μ) p = chi γ p * chi μ p := by
  simp only [chi, Prod.fst_add, Prod.snd_add, zpow_add₀ hp.1, zpow_add₀ hp.2]; ring

theorem chi_neg (γ : ℤ × ℤ) (p : K × K) : chi (-γ) p = (chi γ p)⁻¹ := by
  simp only [chi, Prod.fst_neg, Prod.snd_neg, zpow_neg, mul_inv]

theorem chi_zsmul (k : ℤ) (γ : ℤ × ℤ) (p : K × K) : chi (k • γ) p = (chi γ p) ^ k := by
  simp only [chi, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_zpow]
  rw [mul_comm k γ.1, mul_comm k γ.2, zpow_mul, zpow_mul]

theorem chi_unit_fst (p : K × K) : chi (1, 0) p = p.1 := by simp [chi]

theorem chi_unit_snd (p : K × K) : chi (0, 1) p = p.2 := by simp [chi]

/-- `ddp γ` maps the torus to itself where `1 + e^{−𝒱_γ} ≠ 0`. -/
theorem torus_ddp {p : K × K} (hp : Torus p) (γ : ℤ × ℤ) (hc : 1 + chi (-γ) p ≠ 0) :
    Torus (ddp γ p) :=
  ⟨mul_ne_zero hp.1 (zpow_ne_zero _ hc), mul_ne_zero hp.2 (zpow_ne_zero _ hc)⟩

/-- **The DDP automorphism on every character**:
`e^{𝒱_μ} ∘ K_γ = e^{𝒱_μ}(1 + e^{−𝒱_γ})^{⟨μ, γ⟩}` for all `μ ∈ ℤ²`. -/
theorem chi_ddp (μ γ : ℤ × ℤ) (p : K × K) (hc : 1 + chi (-γ) p ≠ 0) :
    chi μ (ddp γ p) = chi μ p * (1 + chi (-γ) p) ^ pair μ γ := by
  simp only [ddp]
  generalize 1 + chi (-γ) p = c at hc ⊢
  simp only [chi, mul_zpow, ← zpow_mul]
  have e : c ^ (pair (1, 0) γ * μ.1) * c ^ (pair (0, 1) γ * μ.2) = c ^ pair μ γ := by
    rw [← zpow_add₀ hc]; congr 1; simp only [pair]; ring
  rw [← e]; ring

/-- A point of the torus is determined by the characters of `a, b` when `⟨a, b⟩ = 1`. -/
theorem eq_of_chi {a b : ℤ × ℤ} (hab : pair a b = 1) {p q : K × K} (hp : Torus p)
    (hq : Torus q) (ha : chi a p = chi a q) (hb : chi b p = chi b q) : p = q := by
  have h : a.2 * b.1 - a.1 * b.2 = 1 := by simp only [pair] at hab; linarith
  have e1 : ((1 : ℤ), (0 : ℤ)) = (-b.2) • a + a.2 • b := by
    ext <;> simp <;> linarith
  have e2 : ((0 : ℤ), (1 : ℤ)) = b.1 • a + (-a.1) • b := by
    ext <;> simp <;> linarith
  have k1 : ∀ r : K × K, Torus r → r.1 = (chi a r) ^ (-b.2) * (chi b r) ^ a.2 := by
    intro r hr
    rw [← chi_unit_fst r, e1, chi_add hr, chi_zsmul, chi_zsmul]
  have k2 : ∀ r : K × K, Torus r → r.2 = (chi a r) ^ b.1 * (chi b r) ^ (-a.1) := by
    intro r hr
    rw [← chi_unit_snd r, e2, chi_add hr, chi_zsmul, chi_zsmul]
  ext
  · rw [k1 p hp, k1 q hq, ha, hb]
  · rw [k2 p hp, k2 q hq, ha, hb]

end DDP

/-! ### P2. The pentagon -/

section Pentagon

variable {K : Type*} [Field K]

/-- **The pentagon identity** for any two classes with `⟨a, b⟩ = 1`:
`K_b ∘ K_a = K_a ∘ K_{a+b} ∘ K_b` (the automorphism of the ray of `a` applied first on the
left, that of `b` first on the right), off the zeros of `1 + u`, `1 + v`, `1 + u + uv`, where
`u = e^{𝒱_a}`, `v = e^{𝒱_b}`.

Companion paper on the cubic oscillator: the pentagon across the wall -/
theorem ddp_pentagon_general {a b : ℤ × ℤ} (hab : pair a b = 1) {p : K × K} (hp : Torus p)
    (hu1 : 1 + chi a p ≠ 0) (hv1 : 1 + chi b p ≠ 0) (huv : 1 + chi a p + chi a p * chi b p ≠ 0) :
    ddp b (ddp a p) = ddp a (ddp (a + b) (ddp b p)) := by
  have hba : pair b a = -1 := by rw [pair_antisymm, hab]
  have haa : pair a a = 0 := pair_self a
  have hbb : pair b b = 0 := pair_self b
  have haab : pair a (a + b) = 1 := by rw [pair_add_right, haa, hab]; ring
  have hbab : pair b (a + b) = -1 := by rw [pair_add_right, hba, hbb]; ring
  set u := chi a p with hu
  set v := chi b p with hv
  have u0 : u ≠ 0 := chi_ne_zero hp a
  have v0 : v ≠ 0 := chi_ne_zero hp b
  have hu1' : u + 1 ≠ 0 := by rwa [add_comm]
  have hv1' : v + 1 ≠ 0 := by rwa [add_comm]
  have huv' : u * v + u + 1 ≠ 0 := by intro h; apply huv; linear_combination h
  -- left side, first step
  have c1 : 1 + chi (-a) p = (u + 1) / u := by rw [chi_neg, ← hu]; field_simp
  have c1n : 1 + chi (-a) p ≠ 0 := by rw [c1]; exact div_ne_zero hu1' u0
  set p1 := ddp a p with hp1
  have tp1 : Torus p1 := torus_ddp hp a c1n
  have a1 : chi a p1 = u := by rw [hp1, chi_ddp _ _ _ c1n, haa, zpow_zero, mul_one]
  have b1 : chi b p1 = v * u / (u + 1) := by
    rw [hp1, chi_ddp _ _ _ c1n, hba, c1, ← hv, zpow_neg_one, inv_div]; ring
  -- left side, second step
  have c2 : 1 + chi (-b) p1 = (u * v + u + 1) / (u * v) := by
    rw [chi_neg, b1]; field_simp; ring
  have c2n : 1 + chi (-b) p1 ≠ 0 := by rw [c2]; exact div_ne_zero huv' (mul_ne_zero u0 v0)
  have tL : Torus (ddp b p1) := torus_ddp tp1 b c2n
  have aL : chi a (ddp b p1) = (u * v + u + 1) / v := by
    rw [chi_ddp _ _ _ c2n, hab, zpow_one, a1, c2]; field_simp
  have bL : chi b (ddp b p1) = v * u / (u + 1) := by
    rw [chi_ddp _ _ _ c2n, hbb, zpow_zero, mul_one, b1]
  -- right side, first step
  have c3 : 1 + chi (-b) p = (v + 1) / v := by rw [chi_neg, ← hv]; field_simp
  have c3n : 1 + chi (-b) p ≠ 0 := by rw [c3]; exact div_ne_zero hv1' v0
  set q1 := ddp b p with hq1
  have tq1 : Torus q1 := torus_ddp hp b c3n
  have a3 : chi a q1 = u * (v + 1) / v := by
    rw [hq1, chi_ddp _ _ _ c3n, hab, zpow_one, c3, ← hu]; ring
  have b3 : chi b q1 = v := by rw [hq1, chi_ddp _ _ _ c3n, hbb, zpow_zero, mul_one]
  -- right side, second step
  have c4 : 1 + chi (-(a + b)) q1 = (u * v + u + 1) / (u * (v + 1)) := by
    rw [chi_neg, chi_add tq1, a3, b3]; field_simp
  have c4n : 1 + chi (-(a + b)) q1 ≠ 0 := by
    rw [c4]; exact div_ne_zero huv' (mul_ne_zero u0 hv1')
  set q2 := ddp (a + b) q1 with hq2
  have tq2 : Torus q2 := torus_ddp tq1 (a + b) c4n
  have a4 : chi a q2 = (u * v + u + 1) / v := by
    rw [hq2, chi_ddp _ _ _ c4n, haab, zpow_one, a3, c4]; field_simp
  have b4 : chi b q2 = v * u * (v + 1) / (u * v + u + 1) := by
    rw [hq2, chi_ddp _ _ _ c4n, hbab, zpow_neg_one, b3, c4, inv_div]; ring
  -- right side, third step
  have c5 : 1 + chi (-a) q2 = (u + 1) * (v + 1) / (u * v + u + 1) := by
    rw [chi_neg, a4, inv_div, eq_div_iff huv', add_mul, div_mul_cancel₀ _ huv']; ring
  have c5n : 1 + chi (-a) q2 ≠ 0 := by
    rw [c5]; exact div_ne_zero (mul_ne_zero hu1' hv1') huv'
  have tR : Torus (ddp a q2) := torus_ddp tq2 a c5n
  have aR : chi a (ddp a q2) = (u * v + u + 1) / v := by
    rw [chi_ddp _ _ _ c5n, haa, zpow_zero, mul_one, a4]
  have bR : chi b (ddp a q2) = v * u / (u + 1) := by
    have h' : u * (v + 1) + 1 ≠ 0 := by intro h; apply huv'; linear_combination h
    rw [chi_ddp _ _ _ c5n, hba, zpow_neg_one, b4, c5, inv_div]; field_simp
  exact eq_of_chi hab tL tR (by rw [aL, aR]) (by rw [bL, bR])

/-- **The wall map** `𝔖(x, y) = (xy/(1 + x + y), y/(1 + x))` (the wall map): the Stokes
automorphism from `θ⁻ ∈ (A − π, A)` to `θ⁺ ∈ (A, A + π)` across the wall `A − B = π`, in the
coordinates `x = e^{𝒱(γ₋)}`, `y = e^{𝒱(γ₊)}`.

Companion paper on the cubic oscillator: the pentagon across the wall (a) -/
def wallS (p : K × K) : K × K := (p.1 * p.2 / (1 + p.1 + p.2), p.2 / (1 + p.1))

/-- **Two-state path** (the pentagon theorem (b)): the rays of `−γ₋` and then `γ₊`; the
composition of the two DDP automorphisms is `𝔖`.

Companion paper on the cubic oscillator: the pentagon across the wall (b) -/
theorem two_state_path {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) (hx1 : 1 + x ≠ 0)
    (hxy : 1 + x + y ≠ 0) : ddp (0, 1) (ddp (-1, 0) (x, y)) = wallS (x, y) := by
  rw [ddp_neg_minus, ddp_plus]
  have hx1' : x + 1 ≠ 0 := by rwa [add_comm]
  simp only [wallS, Prod.mk.injEq, and_true]
  rw [div_eq_div_iff (by
      rw [show 1 + (y / (1 + x))⁻¹ = (1 + x + y) / y by field_simp; ring]
      exact div_ne_zero hxy hy) hxy]
  field_simp; ring

/-- **Three-state path** (the pentagon theorem (c)): the rays of `γ₊`, `γ₊ − γ₋`, `−γ₋` in this
order; the composition is again `𝔖`. With `a = −γ₋`, `b = γ₊` (`⟨a, b⟩ = 1`) this is the
pentagon identity `ddp_pentagon_general`.

Companion paper on the cubic oscillator: the pentagon across the wall (c) -/
theorem three_state_path {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) (hx1 : 1 + x ≠ 0)
    (hy1 : 1 + y ≠ 0) (hxy : 1 + x + y ≠ 0) :
    ddp (-1, 0) (ddp (-1, 1) (ddp (0, 1) (x, y))) = wallS (x, y) := by
  have hab : pair ((-1, 0) : ℤ × ℤ) (0, 1) = 1 := by decide
  have hp : Torus (x, y) := ⟨hx, hy⟩
  have hu : chi ((-1, 0) : ℤ × ℤ) (x, y) = x⁻¹ := by simp [chi]
  have hv : chi ((0, 1) : ℤ × ℤ) (x, y) = y := by simp [chi]
  have key := ddp_pentagon_general hab hp
    (by rw [hu]; rw [show 1 + x⁻¹ = (x + 1) / x by field_simp]
        exact div_ne_zero (by rwa [add_comm]) hx)
    (by rw [hv]; exact hy1)
    (by rw [hu, hv, show 1 + x⁻¹ + x⁻¹ * y = (1 + x + y) / x by field_simp; ring]
        exact div_ne_zero hxy hx)
  rw [show ((-1, 0) : ℤ × ℤ) + (0, 1) = (-1, 1) by decide] at key
  rw [← key, two_state_path hx hy hx1 hxy]

/-- The other wall `A − B = 2π` (`a = γ₊`, `b = γ₋`, bound class `γ₊ + γ₋`): the general
pentagon contains `DetTSystem.StokesB.ddp_pentagon`.

Companion paper on the cubic oscillator: the pentagon across the wall, last sentence -/
theorem ddp_pentagon_other_wall {X Y : K} (hX : X ≠ 0) (hY : Y ≠ 0) (hX1 : 1 + X ≠ 0)
    (hY1 : 1 + Y ≠ 0) (hXY : X * Y + Y + 1 ≠ 0) :
    ddp (1, 0) (ddp (0, 1) (X, Y)) = ddp (0, 1) (ddp (1, 1) (ddp (1, 0) (X, Y))) := by
  have hab : pair ((0, 1) : ℤ × ℤ) (1, 0) = 1 := by decide
  have key := ddp_pentagon_general hab (p := (X, Y)) ⟨hX, hY⟩
    (by simpa [chi] using hY1) (by simpa [chi] using hX1)
    (by simp only [chi]; simp; intro h; apply hXY; linear_combination h)
  rwa [show ((0, 1) : ℤ × ℤ) + (1, 0) = (1, 1) by decide] at key

end Pentagon

/-! ### P3. The five-periodic recursion -/

/-- A solution of the recursion `Y_{n−1}Y_{n+1} = 1 + Y_n` on `ℤ` without zeros: the rotated
determinants `Y_n(ħ) = 𝔡(e^{−2πin}ħ)` at a fixed `ħ` off the zeros.

Companion paper on the cubic oscillator: the determinant in arg ħ in the three-state chamber -/
structure TSys (K : Type*) [Field K] where
  /-- The sequence. -/
  Y : ℤ → K
  /-- The exchange relation. -/
  exch : ∀ n, Y (n - 1) * Y (n + 1) = 1 + Y n
  /-- No zeros. -/
  ne_zero : ∀ n, Y n ≠ 0

namespace TSys

variable {K : Type*} [Field K] (T : TSys K)

theorem exch' (n : ℤ) : T.Y n * T.Y (n + 2) = 1 + T.Y (n + 1) := by
  have := T.exch (n + 1)
  rwa [show n + 1 - 1 = n by ring, show n + 1 + 1 = n + 2 by ring] at this

theorem add_two (n : ℤ) : T.Y (n + 2) = (1 + T.Y (n + 1)) / T.Y n := by
  rw [eq_div_iff (T.ne_zero n), mul_comm, T.exch']

theorem add_three (n : ℤ) :
    T.Y (n + 3) = (1 + T.Y n + T.Y (n + 1)) / (T.Y n * T.Y (n + 1)) := by
  have h3 : T.Y (n + 3) = (1 + T.Y (n + 2)) / T.Y (n + 1) := by
    have := T.add_two (n + 1)
    rwa [show n + 1 + 2 = n + 3 by ring, show n + 1 + 1 = n + 2 by ring] at this
  rw [h3, T.add_two n]
  have := T.ne_zero n; have := T.ne_zero (n + 1)
  field_simp; ring

theorem add_four (n : ℤ) : T.Y (n + 4) = (1 + T.Y n) / T.Y (n + 1) := by
  have h4 : T.Y (n + 4) = (1 + T.Y (n + 3)) / T.Y (n + 2) := by
    have := T.add_two (n + 2)
    rwa [show n + 2 + 2 = n + 4 by ring, show n + 2 + 1 = n + 3 by ring] at this
  have h2 := T.add_two n
  have n2 := T.ne_zero (n + 2)
  have n0 := T.ne_zero n; have n1 := T.ne_zero (n + 1)
  have h1 : 1 + T.Y (n + 1) ≠ 0 := by
    intro h; apply n2; rw [h2, h, zero_div]
  rw [h4, T.add_three n, h2]
  field_simp; ring

/-- **Zamolodchikov periodicity** (the `A₂` `Y`-system, Lyness's 5-cycle): `Y_{n+5} = Y_n`.

Companion paper on the cubic oscillator: the determinant in arg ħ in the three-state chamber -/
theorem add_five (n : ℤ) : T.Y (n + 5) = T.Y n := by
  have h5 : T.Y (n + 5) = (1 + T.Y (n + 4)) / T.Y (n + 3) := by
    have := T.add_two (n + 3)
    rwa [show n + 3 + 2 = n + 5 by ring, show n + 3 + 1 = n + 4 by ring] at this
  have n3 := T.ne_zero (n + 3)
  have n0 := T.ne_zero n; have n1 := T.ne_zero (n + 1)
  have h3 := T.add_three n
  have h1 : 1 + T.Y n + T.Y (n + 1) ≠ 0 := by
    intro h; apply n3; rw [h3, h, zero_div]
  rw [h5, T.add_four n, h3]
  field_simp; ring

theorem add_mul_five (n k : ℤ) : T.Y (n + 5 * k) = T.Y n := by
  induction k using Int.induction_on with
  | zero => simp
  | succ i ih => rw [show n + 5 * (i + 1 : ℤ) = n + 5 * i + 5 by ring, T.add_five, ih]
  | pred i ih =>
    rw [← ih, show n + 5 * (-(i : ℤ)) = n + 5 * (-(i : ℤ) - 1) + 5 by ring, T.add_five]

theorem congr {n m : ℤ} (h : n ≡ m [ZMOD 5]) : T.Y n = T.Y m := by
  obtain ⟨k, hk⟩ := (Int.modEq_iff_dvd.mp h.symm)
  rw [show n = m + 5 * k by linarith, T.add_mul_five]

/-- `Y_k = f_{3k}`: `−2k ≡ 3k (mod 5)`.

Companion paper on the cubic oscillator: exact chambers and clusters in the three-state chamber, proof -/
theorem three_mul_eq_neg_two_mul (k : ℤ) : ((-2 * k : ℤ) : ZMod 5) = ((3 * k : ℤ) : ZMod 5) := by
  push_cast
  rw [show (-2 : ZMod 5) = 3 by decide]

/-! #### The jump identities (G2) of the three-state Stokes theorem -/

/-- Ray `ψ_{m+1}` of the series of `c_m`: `Y_{m+1}/(Y_m Y_{m+2}) = 1/(1 + 1/Y_{m+1})`.

Companion paper on the cubic oscillator: the Stokes jumps in the three-state chamber, proof, (G2) -/
theorem jump_one (m : ℤ) :
    T.Y (m + 1) / (T.Y m * T.Y (m + 2)) = 1 / (1 + (T.Y (m + 1))⁻¹) := by
  have hm := T.exch' m
  have n1 := T.ne_zero (m + 1)
  have h1 : 1 + T.Y (m + 1) ≠ 0 := by
    rw [← hm]; exact mul_ne_zero (T.ne_zero m) (T.ne_zero (m + 2))
  rw [hm]
  generalize T.Y (m + 1) = y at n1 h1 ⊢
  rw [show 1 + y⁻¹ = (1 + y) / y by field_simp; ring, one_div_div]

/-- Ray `ψ_{m+2}`: `Y_{m+2}/(Y_{m+1}Y_{m+3}) = 1/(1 + 1/Y_{m+2})`.

Companion paper on the cubic oscillator: the Stokes jumps in the three-state chamber, proof, (G2) -/
theorem jump_two (m : ℤ) :
    T.Y (m + 2) / (T.Y (m + 1) * T.Y (m + 3)) = 1 / (1 + (T.Y (m + 2))⁻¹) := by
  have := T.jump_one (m + 1)
  rwa [show m + 1 + 1 = m + 2 by ring, show m + 1 + 2 = m + 3 by ring] at this

/-- Ray `ψ_{m+4}`: `Y_{m+3}Y_{m+5}/Y_{m+4} = 1 + 1/Y_{m+4}`.

Companion paper on the cubic oscillator: the Stokes jumps in the three-state chamber, proof, (G2) -/
theorem jump_four (m : ℤ) :
    T.Y (m + 3) * T.Y (m + 5) / T.Y (m + 4) = 1 + (T.Y (m + 4))⁻¹ := by
  have h := T.exch' (m + 3)
  rw [show m + 3 + 2 = m + 5 by ring, show m + 3 + 1 = m + 4 by ring] at h
  have := T.ne_zero (m + 4)
  rw [h]; field_simp; ring

/-- Ray `ψ_{m+5}`: `Y_{m+4}Y_{m+6}/Y_{m+5} = 1 + 1/Y_{m+5}`.

Companion paper on the cubic oscillator: the Stokes jumps in the three-state chamber, proof, (G2) -/
theorem jump_five (m : ℤ) :
    T.Y (m + 4) * T.Y (m + 6) / T.Y (m + 5) = 1 + (T.Y (m + 5))⁻¹ := by
  have := T.jump_four (m + 1)
  rwa [show m + 1 + 3 = m + 4 by ring, show m + 1 + 5 = m + 6 by ring,
    show m + 1 + 4 = m + 5 by ring] at this

/-! #### The five chamber formulas of the three-state chamber corollary (b) -/

/-- `k ≡ 0`: `𝔡 = Y_0 = Y_k`.

Companion paper on the cubic oscillator: exact chambers and clusters in the three-state chamber (b) -/
theorem chamber_zero {k : ℤ} (hk : k ≡ 0 [ZMOD 5]) : T.Y 0 = T.Y k := (T.congr hk).symm

/-- `k ≡ 1`: `𝔡 = (1 + Y_k)/Y_{k+1}`.

Companion paper on the cubic oscillator: exact chambers and clusters in the three-state chamber (b) -/
theorem chamber_one {k : ℤ} (hk : k ≡ 1 [ZMOD 5]) : T.Y 0 = (1 + T.Y k) / T.Y (k + 1) := by
  rw [T.congr (show (0 : ℤ) ≡ k - 1 [ZMOD 5] from
    (Int.ModEq.sub_right 1 hk).symm.trans (by simp [Int.ModEq])), eq_div_iff (T.ne_zero _), T.exch]

/-- `k ≡ 2`: `𝔡 = (1 + Y_k + Y_{k+1})/(Y_k Y_{k+1})`.

Companion paper on the cubic oscillator: exact chambers and clusters in the three-state chamber (b) -/
theorem chamber_two {k : ℤ} (hk : k ≡ 2 [ZMOD 5]) :
    T.Y 0 = (1 + T.Y k + T.Y (k + 1)) / (T.Y k * T.Y (k + 1)) := by
  rw [← T.add_three k]
  exact (T.congr ((Int.ModEq.add_right 3 hk).trans (by decide))).symm

/-- `k ≡ 3`: `𝔡 = (1 + Y_{k+1})/Y_k`.

Companion paper on the cubic oscillator: exact chambers and clusters in the three-state chamber (b) -/
theorem chamber_three {k : ℤ} (hk : k ≡ 3 [ZMOD 5]) : T.Y 0 = (1 + T.Y (k + 1)) / T.Y k := by
  rw [← T.add_two k]
  exact (T.congr ((Int.ModEq.add_right 2 hk).trans (by decide))).symm

/-- `k ≡ 4`: `𝔡 = Y_{k+1}`.

Companion paper on the cubic oscillator: exact chambers and clusters in the three-state chamber (b) -/
theorem chamber_four {k : ℤ} (hk : k ≡ 4 [ZMOD 5]) : T.Y 0 = T.Y (k + 1) :=
  (T.congr ((Int.ModEq.add_right 1 hk).trans (by decide))).symm

/-- **The clusters around the pentagon** (the pentagon theorem (c), proof): `f_m = Y_{k+2m}`
satisfies `f_n f_{n+1} = 1 + f_{n+3}` on `ℤ/5`, with `Y_k, Y_{k+1}, …, Y_{k+4}` equal to
`f₀, f₃, f₁, f₄, f₂`.

Companion paper on the cubic oscillator: the pentagon across the wall, proof of (c) -/
theorem pentagon_cluster (k : ℤ) :
    let f : ZMod 5 → K := fun m => T.Y (k + 2 * (m.val : ℤ))
    (∀ n, f n * f (n + 1) = 1 + f (n + 3)) ∧ (∀ n, f n ≠ 0) ∧
      f 0 = T.Y k ∧ f 3 = T.Y (k + 1) ∧ f 1 = T.Y (k + 2) ∧ f 4 = T.Y (k + 3) ∧
        f 2 = T.Y (k + 4) := by
  intro f
  have v0 : f 0 = T.Y k := by simp [f]
  have v1 : f 1 = T.Y (k + 2) := by simp [f]; rfl
  have v2 : f 2 = T.Y (k + 4) := by
    show T.Y (k + 2 * ((2 : ZMod 5).val : ℤ)) = _
    rw [show ((2 : ZMod 5).val : ℤ) = 2 by rfl]; ring_nf
  have v3 : f 3 = T.Y (k + 1) := by
    show T.Y (k + 2 * ((3 : ZMod 5).val : ℤ)) = _
    rw [show ((3 : ZMod 5).val : ℤ) = 3 by rfl, show k + 2 * 3 = k + 1 + 5 by ring, T.add_five]
  have v4 : f 4 = T.Y (k + 3) := by
    show T.Y (k + 2 * ((4 : ZMod 5).val : ℤ)) = _
    rw [show ((4 : ZMod 5).val : ℤ) = 4 by rfl, show k + 2 * 4 = k + 3 + 5 by ring, T.add_five]
  refine ⟨?_, fun n => T.ne_zero _, v0, v3, v1, v4, v2⟩
  intro n
  fin_cases n
  · show f 0 * f 1 = 1 + f 3
    rw [v0, v1, v3, T.exch']
  · show f 1 * f 2 = 1 + f 4
    rw [v1, v2, v4]
    have := T.exch' (k + 2); ring_nf at this ⊢; rw [this]
  · show f 2 * f 3 = 1 + f 0
    rw [v2, v3, v0]
    have := T.exch' (k + 4)
    rw [show k + 4 + 2 = k + 1 + 5 by ring, T.add_five,
      show k + 4 + 1 = k + 5 by ring, show k + 5 = k + 5 by rfl] at this
    rw [this, show k + 5 = k + 0 + 5 by ring, T.add_five, add_zero]
  · show f 3 * f 4 = 1 + f 1
    rw [v3, v4, v1]
    have := T.exch' (k + 1); ring_nf at this ⊢; rw [this]
  · show f 4 * f 0 = 1 + f 2
    rw [v4, v0, v2]
    have := T.exch' (k + 3)
    rw [show k + 3 + 2 = k + 5 by ring, show k + 5 = k + 0 + 5 by ring, T.add_five, add_zero,
      show k + 3 + 1 = k + 4 by ring] at this
    rw [this]

end TSys

/-! ### P4. The charge lattice of the three-state chamber -/

/-- An induction principle on `ℤ` for predicates with `P n ↔ P (n + 1)`. -/
theorem int_induction_iff {P : ℤ → Prop} (h0 : P 0) (hs : ∀ n, P n ↔ P (n + 1)) (n : ℤ) :
    P n := by
  induction n using Int.induction_on with
  | zero => exact h0
  | succ i ih => exact (hs i).mp ih
  | pred i ih => exact (hs (-(i : ℤ) - 1)).mpr (by rwa [sub_add_cancel])

/-- The classes of the three-state chamber, extended to `n ∈ ℤ`: `c_{n+3} = −c_n`,
`c₂ = c₁ + c₃`, `⟨c₃, c₁⟩ = 1`.

Companion paper on the cubic oscillator: the three-state chamber -/
structure ThreeStateClasses where
  /-- The classes `c_n ∈ ℤ²`. -/
  c : ℤ → ℤ × ℤ
  /-- `c_{n+3} = −c_n`. -/
  c_add_three : ∀ n, c (n + 3) = -c n
  /-- `c₂ = c₁ + c₃`. -/
  c_two : c 2 = c 1 + c 3
  /-- `⟨c₃, c₁⟩ = 1`. -/
  pair_three_one : pair (c 3) (c 1) = 1

namespace ThreeStateClasses

variable (D : ThreeStateClasses)

theorem c_zero : D.c 0 = -D.c 3 := by
  have := D.c_add_three 0
  rw [zero_add] at this; rw [this, neg_neg]

/-- `c_{n+2} = c_{n+1} − c_n`, equivalently `c_{n−1} + c_{n+1} = c_n`.

Companion paper on the cubic oscillator: the three-state chamber -/
theorem c_add_two (n : ℤ) : D.c (n + 2) = D.c (n + 1) - D.c n := by
  have key : ∀ n, D.c (n + 2) - D.c (n + 1) + D.c n = 0 := by
    apply int_induction_iff
    · rw [zero_add, zero_add, D.c_two, D.c_zero]; abel
    · intro n
      have e : D.c (n + 1 + 2) - D.c (n + 1 + 1) + D.c (n + 1) =
          -(D.c (n + 2) - D.c (n + 1) + D.c n) := by
        rw [show n + 1 + 2 = n + 3 by ring, show n + 1 + 1 = n + 2 by ring, D.c_add_three]
        abel
      rw [e, neg_eq_zero]
  rw [← sub_eq_zero, ← key n]; abel

theorem c_sub_add_add (n : ℤ) : D.c (n - 1) + D.c (n + 1) = D.c n := by
  have := D.c_add_two (n - 1)
  rw [show n - 1 + 2 = n + 1 by ring, sub_add_cancel] at this
  rw [this]; abel

/-- `⟨c_{n+1}, c_n⟩ = 1` for all `n`.

Companion paper on the cubic oscillator: the three-state chamber -/
theorem pair_succ (n : ℤ) : pair (D.c (n + 1)) (D.c n) = 1 := by
  apply int_induction_iff (P := fun n => pair (D.c (n + 1)) (D.c n) = 1)
  · show pair (D.c (0 + 1)) (D.c 0) = 1
    rw [zero_add, D.c_zero, pair_neg_right, pair_antisymm, D.pair_three_one]; ring
  · intro n
    show _ ↔ pair (D.c (n + 1 + 1)) (D.c (n + 1)) = 1
    rw [show n + 1 + 1 = n + 2 by ring, D.c_add_two, pair_sub_left, pair_self,
      pair_antisymm (D.c n)]
    constructor <;> intro h <;> linarith

theorem pair_add_one (n : ℤ) : pair (D.c n) (D.c (n + 1)) = -1 := by
  rw [pair_antisymm, D.pair_succ]

theorem pair_add_two (n : ℤ) : pair (D.c n) (D.c (n + 2)) = -1 := by
  rw [D.c_add_two, pair_sub_right, D.pair_add_one, pair_self]; ring

theorem pair_add_three (n : ℤ) : pair (D.c n) (D.c (n + 3)) = 0 := by
  rw [D.c_add_three, pair_neg_right, pair_self, neg_zero]

theorem pair_add_four (n : ℤ) : pair (D.c n) (D.c (n + 4)) = 1 := by
  rw [show n + 4 = n + 1 + 3 by ring, D.c_add_three, pair_neg_right, D.pair_add_one]; ring

theorem pair_add_five (n : ℤ) : pair (D.c n) (D.c (n + 5)) = 1 := by
  rw [show n + 5 = n + 2 + 3 by ring, D.c_add_three, pair_neg_right, D.pair_add_two]; ring

theorem c_add_six (n : ℤ) : D.c (n + 6) = D.c n := by
  rw [show n + 6 = n + 3 + 3 by ring, D.c_add_three, D.c_add_three, neg_neg]

theorem c_add_mul_six (n k : ℤ) : D.c (n + 6 * k) = D.c n := by
  induction k using Int.induction_on with
  | zero => simp
  | succ i ih => rw [show n + 6 * (i + 1 : ℤ) = n + 6 * i + 6 by ring, D.c_add_six, ih]
  | pred i ih =>
    rw [← ih, show n + 6 * (-(i : ℤ)) = n + 6 * (-(i : ℤ) - 1) + 6 by ring, D.c_add_six]

theorem c_ne_zero (n : ℤ) : D.c n ≠ 0 := by
  intro h
  have := D.pair_succ n
  rw [h] at this; simp [pair] at this

/-- **Six classes**: `c_i = c_j` if and only if `i ≡ j (mod 6)`; so `c_m, …, c_{m+5}` are the
six distinct classes `±c₁, ±c₂, ±c₃`.

Companion paper on the cubic oscillator: the three-state chamber -/
theorem c_eq_iff (i j : ℤ) : D.c i = D.c j ↔ i ≡ j [ZMOD 6] := by
  constructor
  · intro h
    have hr0 : 0 ≤ (j - i) % 6 := Int.emod_nonneg _ (by norm_num)
    have hr6 : (j - i) % 6 < 6 := Int.emod_lt_of_pos _ (by norm_num)
    have hj : j = i + (j - i) % 6 + 6 * ((j - i) / 6) := by
      have := Int.emod_add_mul_ediv (j - i) 6; linarith
    rw [hj, D.c_add_mul_six] at h
    have hmod : i ≡ j [ZMOD 6] ↔ (j - i) % 6 = 0 := by
      rw [Int.modEq_iff_dvd]; exact Int.dvd_iff_emod_eq_zero
    rw [hmod]
    interval_cases hr : (j - i) % 6
    · rfl
    · exfalso; have := D.pair_add_one i; rw [← h, pair_self] at this; norm_num at this
    · exfalso; have := D.pair_add_two i; rw [← h, pair_self] at this; norm_num at this
    · exfalso
      rw [D.c_add_three] at h
      apply D.c_ne_zero i
      have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h
      simp only [Prod.fst_neg, Prod.snd_neg] at h1 h2
      ext <;> simp <;> omega
    · exfalso; have := D.pair_add_four i; rw [← h, pair_self] at this; norm_num at this
    · exfalso; have := D.pair_add_five i; rw [← h, pair_self] at this; norm_num at this
  · intro h
    obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp h
    rw [show j = i + 6 * k by linarith, D.c_add_mul_six]

/-- The six classes `c₀, …, c₅` are `−c₃, c₁, c₁ + c₃, c₃, −c₁, −c₁ − c₃`.

Companion paper on the cubic oscillator: the three-state chamber -/
theorem six_classes :
    D.c 0 = -D.c 3 ∧ D.c 2 = D.c 1 + D.c 3 ∧ D.c 4 = -D.c 1 ∧ D.c 5 = -D.c 2 :=
  ⟨D.c_zero, D.c_two, by simpa using D.c_add_three 1, by simpa using D.c_add_three 2⟩

/-- Every class occurs among any six consecutive indices.

Companion paper on the cubic oscillator: exact chambers and clusters in the three-state chamber (a), the Stokes jumps in the three-state chamber (iv) (`Ω = 1` on each class) -/
theorem exists_index (m n : ℤ) : ∃ k, m ≤ k ∧ k < m + 6 ∧ D.c k = D.c n := by
  refine ⟨m + (n - m) % 6, by linarith [Int.emod_nonneg (n - m) (by norm_num : (6 : ℤ) ≠ 0)],
    by linarith [Int.emod_lt_of_pos (n - m) (by norm_num : (0 : ℤ) < 6)], ?_⟩
  rw [D.c_eq_iff, Int.modEq_iff_dvd]
  have := Int.emod_add_mul_ediv (n - m) 6
  exact ⟨(n - m) / 6, by linarith⟩

end ThreeStateClasses

/-- The table `γ₋, γ₊, γ₊ − γ₋, −γ₋, −γ₊, γ₋ − γ₊` (`γ₋ = (1, 0)`, `γ₊ = (0, 1)`). -/
def stdTab : ZMod 6 → ℤ × ℤ := ![(1, 0), (0, 1), (-1, 1), (-1, 0), (0, -1), (1, -1)]

/-- The table `γ₋, γ₊ + γ₋, γ₊, −γ₋, −γ₊ − γ₋, −γ₊`. -/
def otherTab : ZMod 6 → ℤ × ℤ := ![(1, 0), (1, 1), (0, 1), (-1, 0), (-1, -1), (0, -1)]

/-- **The classes beyond the wall `A − B = π`** (`b > 0`, `a > 0`): `c₁ = γ₊`, `c₂ = γ₊ − γ₋`,
`c₃ = −γ₋`, hence `⟨c₃, c₁⟩ = ⟨−γ₋, γ₊⟩ = 1`.

Companion paper on the cubic oscillator: the three-state chamber -/
def stdClasses : ThreeStateClasses where
  c n := stdTab (n : ZMod 6)
  c_add_three n := by
    push_cast
    generalize (n : ZMod 6) = x
    revert x; decide
  c_two := by decide
  pair_three_one := by decide

/-- **The classes beyond the wall `A − B = 2π`**: `c₀ = γ₋`, `c₁ = γ₊ + γ₋`, `c₂ = γ₊`.

Companion paper on the cubic oscillator: the Stokes jumps in the three-state chamber, remark after it -/
def otherClasses : ThreeStateClasses where
  c n := otherTab (n : ZMod 6)
  c_add_three n := by
    push_cast
    generalize (n : ZMod 6) = x
    revert x; decide
  c_two := by decide
  pair_three_one := by decide

theorem stdClasses_eq :
    stdClasses.c 1 = (0, 1) ∧ stdClasses.c 2 = (-1, 1) ∧ stdClasses.c 3 = (-1, 0) ∧
      ((Finset.range 6).image (fun n : ℕ => stdClasses.c n) =
        {(0, 1), (0, -1), (1, 0), (-1, 0), (-1, 1), (1, -1)}) := by
  decide

theorem otherClasses_eq :
    otherClasses.c 0 = (1, 0) ∧ otherClasses.c 1 = (1, 1) ∧ otherClasses.c 2 = (0, 1) ∧
      ((Finset.range 6).image (fun n : ℕ => otherClasses.c n) =
        {(0, 1), (0, -1), (1, 0), (-1, 0), (1, 1), (-1, -1)}) := by
  decide

/-! ### P5. The phases and the rays -/

/-- The phases and classes of the three-state chamber: `ψ_{n+3} = ψ_n + π`,
`ψ₁ < ψ₂ < ψ₃ < ψ₁ + π`.

Companion paper on the cubic oscillator: the three-state chamber -/
structure ThreeStateData extends ThreeStateClasses where
  /-- The phases `ψ_n`. -/
  ψ : ℤ → ℝ
  /-- `ψ_{n+3} = ψ_n + π`. -/
  ψ_add_three : ∀ n, ψ (n + 3) = ψ n + π
  ψ_one_lt_two : ψ 1 < ψ 2
  ψ_two_lt_three : ψ 2 < ψ 3
  ψ_three_lt : ψ 3 < ψ 1 + π

/-- A strictly increasing `f : ℤ → ℝ` with `f(n + N) = f(n) + L`, `L > 0`, brackets every real:
there is `m` with `f(m − 1) < x ≤ f(m)`. -/
theorem exists_bracket {f : ℤ → ℝ} (hf : StrictMono f) {N : ℤ} {L : ℝ} (hL : 0 < L)
    (hper : ∀ n, f (n + N) = f n + L) (x : ℝ) : ∃ m, f (m - 1) < x ∧ x ≤ f m := by
  have hmul : ∀ k : ℤ, f (N * k) = f 0 + k * L := by
    intro k
    induction k using Int.induction_on with
    | zero => simp
    | succ i ih => rw [show N * (i + 1 : ℤ) = N * i + N by ring, hper, ih]; push_cast; ring
    | pred i ih =>
      have := hper (N * (-(i : ℤ) - 1))
      rw [show N * (-(i : ℤ) - 1) + N = N * (-(i : ℤ)) by ring, ih] at this
      push_cast at ih this ⊢; linarith
  set k₁ := ⌈(x - f 0) / L⌉
  set k₀ := ⌊(x - f 0) / L⌋ - 1
  have h1 : x ≤ f (N * k₁) := by
    rw [hmul]
    have := Int.le_ceil ((x - f 0) / L)
    have := (div_le_iff₀ hL).mp this
    linarith
  have h0 : f (N * k₀) < x := by
    rw [hmul]
    have := Int.floor_le ((x - f 0) / L)
    have h' : (k₀ : ℝ) < (x - f 0) / L := by
      simp only [k₀]; push_cast; linarith
    have := (lt_div_iff₀ hL).mp h'
    linarith
  obtain ⟨m, hm, hleast⟩ := Int.exists_least_of_bdd (P := fun z => x ≤ f z)
    ⟨N * k₀, fun z hz => le_of_lt (hf.lt_iff_lt.mp (lt_of_lt_of_le h0 hz))⟩ ⟨_, h1⟩
  refine ⟨m, ?_, hm⟩
  by_contra h
  have := hleast (m - 1) (not_lt.mp h)
  linarith

namespace ThreeStateData

variable (D : ThreeStateData)

theorem ψ_add_mul_three (n k : ℤ) : D.ψ (n + 3 * k) = D.ψ n + k * π := by
  induction k using Int.induction_on with
  | zero => simp
  | succ i ih =>
    rw [show n + 3 * (i + 1 : ℤ) = n + 3 * i + 3 by ring, D.ψ_add_three, ih]; push_cast; ring
  | pred i ih =>
    have := D.ψ_add_three (n + 3 * (-(i : ℤ) - 1))
    rw [show n + 3 * (-(i : ℤ) - 1) + 3 = n + 3 * (-(i : ℤ)) by ring, ih] at this
    push_cast at ih this ⊢; linarith

theorem ψ_lt_succ (n : ℤ) : D.ψ n < D.ψ (n + 1) := by
  have hn : n = n % 3 + 3 * (n / 3) := (Int.emod_add_mul_ediv n 3).symm
  have h0 : 0 ≤ n % 3 := Int.emod_nonneg _ (by norm_num)
  have h3 : n % 3 < 3 := Int.emod_lt_of_pos _ (by norm_num)
  rw [hn, show n % 3 + 3 * (n / 3) + 1 = (n % 3 + 1) + 3 * (n / 3) by ring,
    D.ψ_add_mul_three, D.ψ_add_mul_three]
  have h03 := D.ψ_add_three 0
  rw [zero_add] at h03
  interval_cases (n % 3)
  · norm_num; linarith [D.ψ_three_lt]
  · norm_num; linarith [D.ψ_one_lt_two]
  · norm_num; linarith [D.ψ_two_lt_three]

/-- The phases are strictly increasing: `ψ_n < ψ_{n+1}` for all `n`.

Companion paper on the cubic oscillator: the three-state chamber -/
theorem ψ_strictMono : StrictMono D.ψ := strictMono_int_of_lt_succ D.ψ_lt_succ

theorem ψ_add_fifteen (n : ℤ) : D.ψ (n + 15) = D.ψ n + 5 * π := by
  rw [show n + 15 = n + 3 * 5 by ring, D.ψ_add_mul_three]; norm_num

/-- **Fifteen Stokes rays per period `5π`**: for every `φ₀` there is `m` such that the rays
`ψ_k` in `[φ₀, φ₀ + 5π)` are exactly `ψ_m < ψ_{m+1} < … < ψ_{m+14}`.

Companion paper on the cubic oscillator: exact chambers and clusters in the three-state chamber (a) -/
theorem rays_in_period (φ₀ : ℝ) :
    ∃ m : ℤ, ∀ k : ℤ, (φ₀ ≤ D.ψ k ∧ D.ψ k < φ₀ + 5 * π) ↔ (m ≤ k ∧ k < m + 15) := by
  obtain ⟨m, hm1, hm⟩ := exists_bracket D.ψ_strictMono Real.pi_pos D.ψ_add_three φ₀
  refine ⟨m, fun k => ⟨fun ⟨h1, h2⟩ => ⟨?_, ?_⟩, fun ⟨h1, h2⟩ => ⟨?_, ?_⟩⟩⟩
  · by_contra h
    have := D.ψ_strictMono.monotone (show k ≤ m - 1 by omega); linarith
  · by_contra h
    have := D.ψ_strictMono.monotone (show m + 15 ≤ k by omega)
    rw [D.ψ_add_fifteen] at this; linarith
  · exact le_trans hm (D.ψ_strictMono.monotone h1)
  · have := D.ψ_strictMono.monotone (show k ≤ m - 1 + 15 by omega)
    rw [D.ψ_add_fifteen] at this; linarith

theorem card_rays (m : ℤ) : (Finset.Ico m (m + 15)).card = 15 := by simp

/-- **Each pair of cluster variables occurs three times in a period**: among fifteen consecutive chambers
`(ψ_k, ψ_{k+1})`, `m ≤ k < m + 15`, each residue of `k` modulo `5` (the cluster variables
`(Y_k, Y_{k+1})`, and the type of the chamber formula of the three-state chamber corollary (b)) occurs three
times. So there are six single-term chambers (`k ≡ 0, 4`), six two-term (`k ≡ 1, 3`) and three
three-term (`k ≡ 2`).

Companion paper on the cubic oscillator: exact chambers and clusters in the three-state chamber (b), (c) -/
theorem cluster_count (m v : ℤ) : #{k ∈ Ico m (m + 15) | k ≡ v [ZMOD 5]} = 3 := by
  have h := Int.Ico_filter_modEq_card m (m + 15) (by norm_num : (0 : ℤ) < 5) v
  have e : ((m + 15 : ℤ) - v : ℚ) / ((5 : ℤ) : ℚ) = ((m : ℚ) - v) / ((5 : ℤ) : ℚ) + (3 : ℕ) := by
    push_cast; ring
  rw [show ((m + 15 : ℤ) : ℚ) = ((m + 15 : ℤ) : ℚ) from rfl, e, Int.ceil_add_natCast] at h
  push_cast at h
  have : max (3 : ℤ) 0 = 3 := by norm_num
  rw [show ⌈((m : ℚ) - v) / 5⌉ + 3 - ⌈((m : ℚ) - v) / 5⌉ = 3 by ring, this] at h
  exact_mod_cast h

/-- The edge shared by consecutive single-cycle sectors: `ψ_{n+1} + π/2 = ψ_{n+4} − π/2`.

Companion paper on the cubic oscillator: the determinant in arg ħ in the three-state chamber -/
theorem window_edge (n : ℤ) : D.ψ (n + 1) + π / 2 = D.ψ (n + 4) - π / 2 := by
  rw [show n + 4 = n + 1 + 3 by ring, D.ψ_add_three]; ring

/-- The lower edge `ψ_{5q−1} − π/2` of the single-cycle sector of `Y_{5q} = 𝔡`. -/
noncomputable def edge (q : ℤ) : ℝ := D.ψ (5 * q - 1) - π / 2

theorem edge_succ (q : ℤ) : D.edge (q + 1) = D.ψ (5 * q + 1) + π / 2 := by
  simp only [edge]
  rw [show 5 * (q + 1) - 1 = 5 * q + 1 + 3 by ring, D.ψ_add_three]; ring

theorem edge_strictMono : StrictMono D.edge := by
  intro a b h
  simp only [edge]
  have := D.ψ_strictMono (show 5 * a - 1 < 5 * b - 1 by omega)
  linarith

theorem edge_add_three (q : ℤ) : D.edge (q + 3) = D.edge q + 5 * π := by
  simp only [edge]
  rw [show 5 * (q + 3) - 1 = 5 * q - 1 + 15 by ring, D.ψ_add_fifteen]; ring

/-- **The single-cycle sectors are disjoint**: the sectors
`(ψ_{n−1} − π/2, ψ_{n+1} + π/2)`, `n = 5q`, are pairwise disjoint.

Companion paper on the cubic oscillator: the determinant in arg ħ in the three-state chamber -/
theorem windows_disjoint {q q' : ℤ} (h : q ≠ q') :
    Disjoint (Set.Ioo (D.ψ (5 * q - 1) - π / 2) (D.ψ (5 * q + 1) + π / 2))
      (Set.Ioo (D.ψ (5 * q' - 1) - π / 2) (D.ψ (5 * q' + 1) + π / 2)) := by
  have e : ∀ r, D.ψ (5 * r - 1) - π / 2 = D.edge r := fun r => rfl
  rw [e, e, ← edge_succ, ← edge_succ]
  rcases lt_or_gt_of_ne h with h | h
  · have := D.edge_strictMono.monotone (show q + 1 ≤ q' by omega)
    exact Set.disjoint_left.mpr fun x hx hy => by linarith [hx.2, hy.1]
  · have := D.edge_strictMono.monotone (show q' + 1 ≤ q by omega)
    exact Set.disjoint_left.mpr fun x hx hy => by linarith [hx.1, hy.2]

/-- **The closures of the single-cycle sectors cover the line**: every `φ` lies in
`[ψ_{n−1} − π/2, ψ_{n+1} + π/2]` for some `n ≡ 0 (mod 5)`.

Companion paper on the cubic oscillator: the determinant in arg ħ in the three-state chamber -/
theorem windows_cover (φ : ℝ) :
    ∃ n : ℤ, n ≡ 0 [ZMOD 5] ∧ D.ψ (n - 1) - π / 2 ≤ φ ∧ φ ≤ D.ψ (n + 1) + π / 2 := by
  obtain ⟨q, hq1, hq⟩ := exists_bracket D.edge_strictMono (by positivity : (0 : ℝ) < 5 * π)
    D.edge_add_three φ
  refine ⟨5 * (q - 1), ?_, ?_, ?_⟩
  · exact (Int.modEq_zero_iff_dvd).mpr (dvd_mul_right 5 _)
  · exact hq1.le
  · have := D.edge_succ (q - 1)
    rw [sub_add_cancel] at this
    rw [← this]; exact hq

/-- **The singular directions of the series of `c_m`** are `ψ_{m+1}, ψ_{m+2}, ψ_{m+4}, ψ_{m+5}`
(and `ψ_{m+7} = ψ_{m+1} + 2π`): the gaps are positive, less than `π`, and sum to `2π`, as
required by the sectorial gluing lemma with `N = 4`.

Companion paper on the cubic oscillator: the Stokes jumps in the three-state chamber, proof; sectorial gluing -/
theorem glue_gaps (m : ℤ) :
    0 < D.ψ (m + 2) - D.ψ (m + 1) ∧ D.ψ (m + 2) - D.ψ (m + 1) < π ∧
    0 < D.ψ (m + 4) - D.ψ (m + 2) ∧ D.ψ (m + 4) - D.ψ (m + 2) < π ∧
    0 < D.ψ (m + 5) - D.ψ (m + 4) ∧ D.ψ (m + 5) - D.ψ (m + 4) < π ∧
    0 < D.ψ (m + 7) - D.ψ (m + 5) ∧ D.ψ (m + 7) - D.ψ (m + 5) < π ∧
    D.ψ (m + 7) - D.ψ (m + 1) = 2 * π := by
  have s := D.ψ_strictMono
  have e4 : D.ψ (m + 4) = D.ψ (m + 1) + π := by rw [show m + 4 = m + 1 + 3 by ring, D.ψ_add_three]
  have e5 : D.ψ (m + 5) = D.ψ (m + 2) + π := by rw [show m + 5 = m + 2 + 3 by ring, D.ψ_add_three]
  have e7 : D.ψ (m + 7) = D.ψ (m + 4) + π := by rw [show m + 7 = m + 4 + 3 by ring, D.ψ_add_three]
  have a := s (show m + 1 < m + 2 by omega)
  have b := s (show m + 2 < m + 4 by omega)
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith,
    by linarith, by linarith, by linarith⟩

end ThreeStateData

/-- **The phases at `(a, b) = (0, 1)`**: `ψ_n = (2n − 1)π/6`, with the classes `stdClasses`.

Companion paper on the cubic oscillator: the three-state chamber, triangulations and windows in the three-state chamber (proof, the base point) -/
noncomputable def stdData : ThreeStateData where
  toThreeStateClasses := stdClasses
  ψ n := (2 * n - 1) * π / 6
  ψ_add_three n := by push_cast; ring
  ψ_one_lt_two := by push_cast; nlinarith [Real.pi_pos]
  ψ_two_lt_three := by push_cast; nlinarith [Real.pi_pos]
  ψ_three_lt := by push_cast; nlinarith [Real.pi_pos]

/-! ### P6. The jumps in the three-state chamber, with `Ω = 1` -/

/-- The three-state chamber with the rotated determinants: the phases and classes of
`ThreeStateData` and a solution `Y` of the `T`-system (at a fixed `ħ` off the zeros).

Companion paper on the cubic oscillator: the determinant in arg ħ in the three-state chamber, the Stokes jumps in the three-state chamber, exact chambers and clusters in the three-state chamber -/
structure ThreeStateModel (K : Type*) [Field K] extends ThreeStateData, TSys K

namespace ThreeStateModel

variable {K : Type*} [Field K] (M : ThreeStateModel K)

/-- **The Voros monomials of the chamber `(ψ_k, ψ_{k+1})`** (the Voros symbols in cluster variables):
`e^{𝒱(p c_k + q c_{k+1})} = Y_k^p Y_{k+1}^q`; the coordinates are `p = −⟨μ, c_{k+1}⟩`,
`q = ⟨μ, c_k⟩` (as `⟨c_{k+1}, c_k⟩ = 1`).

Companion paper on the cubic oscillator: the Stokes jumps in the three-state chamber (ii) -/
noncomputable def voros (k : ℤ) (μ : ℤ × ℤ) : K :=
  M.Y k ^ (-pair μ (M.c (k + 1))) * M.Y (k + 1) ^ pair μ (M.c k)

/-- `e^{𝒱(c_k)} = Y_k` on `(ψ_k, ψ_{k+1})`. -/
theorem voros_left (k : ℤ) : M.voros k (M.c k) = M.Y k := by
  rw [voros, M.pair_add_one, pair_self]; simp

/-- `e^{𝒱(c_{k+1})} = Y_{k+1}` on `(ψ_k, ψ_{k+1})`. -/
theorem voros_right (k : ℤ) : M.voros k (M.c (k + 1)) = M.Y (k + 1) := by
  rw [voros, pair_self, M.pair_succ]; simp

theorem voros_add (k : ℤ) (μ ν : ℤ × ℤ) :
    M.voros k (μ + ν) = M.voros k μ * M.voros k ν := by
  simp only [voros, pair_add_left, neg_add, zpow_add₀ (M.ne_zero _)]; ring

theorem voros_neg (k : ℤ) (μ : ℤ × ℤ) : M.voros k (-μ) = (M.voros k μ)⁻¹ := by
  simp only [voros, pair_neg_left, neg_neg, zpow_neg, mul_inv, inv_inv]

/-- **The DDP jump across `ψ_{k+1}` with `Ω(c_{k+1}) = 1`** (the three-state chamber corollary (a)):
for every class `μ`, `e^{𝒱_μ}|_{ψ_{k+1}+0} = e^{𝒱_μ}|_{ψ_{k+1}−0}(1 + e^{−𝒱(c_{k+1})})^{⟨μ, c_{k+1}⟩}`.

Companion paper on the cubic oscillator: exact chambers and clusters in the three-state chamber (a) -/
theorem voros_jump (k : ℤ) (μ : ℤ × ℤ) :
    M.voros (k + 1) μ = M.voros k μ * (1 + (M.Y (k + 1))⁻¹) ^ pair μ (M.c (k + 1)) := by
  have hc : M.c (k + 1 + 1) = M.c (k + 1) - M.c k := by
    rw [show k + 1 + 1 = k + 2 by ring]; exact M.c_add_two k
  have hY : M.Y (k + 1 + 1) = (1 + M.Y (k + 1)) * (M.Y k)⁻¹ := by
    rw [show k + 1 + 1 = k + 2 by ring, M.add_two, div_eq_mul_inv]
  have n0 := M.ne_zero k
  have n1 := M.ne_zero (k + 1)
  simp only [voros, hc, hY, pair_sub_right]
  set A := pair μ (M.c (k + 1))
  set B := pair μ (M.c k)
  have h1 : 1 + (M.Y (k + 1))⁻¹ = (1 + M.Y (k + 1)) * (M.Y (k + 1))⁻¹ := by
    field_simp; ring
  rw [h1, neg_sub, zpow_sub₀ n1, mul_zpow, mul_zpow, inv_zpow', inv_zpow', zpow_neg, zpow_neg]
  ring

/-- The active class does not jump: `e^{𝒱(c_{k+1})}` is the same on both sides of `ψ_{k+1}`.

Companion paper on the cubic oscillator: exact chambers and clusters in the three-state chamber (a) -/
theorem voros_active (k : ℤ) : M.voros (k + 1) (M.c (k + 1)) = M.voros k (M.c (k + 1)) := by
  rw [M.voros_jump, pair_self, zpow_zero, mul_one]

/-- In the basis `(c_k, c_{k+1})` the jump across `ψ_{k+1}` is the automorphism `ddp (0, 1)`
of `DetTSystem.StokesB` (the class `(0, 1) = c_{k+1}`, `⟨(0, 1), (1, 0)⟩ = 1 = ⟨c_{k+1}, c_k⟩`):
the cluster variables `(Y_k, Y_{k+1})` become `(e^{𝒱(c_k)}, e^{𝒱(c_{k+1})}) = (Y_{k+1}/Y_{k+2}, Y_{k+1})`.

Companion paper on the cubic oscillator: exact chambers and clusters in the three-state chamber (a), (c) -/
theorem ddp_cluster (k : ℤ) :
    ddp (0, 1) (M.Y k, M.Y (k + 1)) = (M.Y (k + 1) / M.Y (k + 2), M.Y (k + 1)) := by
  rw [ddp_plus]
  have n0 := M.ne_zero k
  have n1 := M.ne_zero (k + 1)
  have n2 := M.ne_zero (k + 2)
  have e := M.exch' k
  simp only [Prod.mk.injEq, and_true]
  have h1 : 1 + (M.Y (k + 1))⁻¹ = M.Y k * M.Y (k + 2) / M.Y (k + 1) := by
    rw [e]; field_simp; ring
  rw [h1]; field_simp

/-- **The jump identities (G2) of the three-state Stokes theorem with the Stokes constants**: for the
series of `c_m`, on each of its four singular rays `ψ_k`, `k = m+1, m+2, m+4, m+5`, the ratio
`exp(G_j − G_{j−1})` of the adjacent single-cycle expressions is
`(1 + 1/Y_k)^{⟨c_m, c_k⟩}`, with `⟨c_m, c_k⟩ = −1, −1, 1, 1`.

Companion paper on the cubic oscillator: the Stokes jumps in the three-state chamber, proof, (G2) and (iii) -/
theorem glue_jumps (m : ℤ) :
    M.Y (m + 1) / (M.Y m * M.Y (m + 2)) =
        (1 + (M.Y (m + 1))⁻¹) ^ pair (M.c m) (M.c (m + 1)) ∧
      M.Y (m + 2) / (M.Y (m + 1) * M.Y (m + 3)) =
        (1 + (M.Y (m + 2))⁻¹) ^ pair (M.c m) (M.c (m + 2)) ∧
      M.Y (m + 3) * M.Y (m + 5) / M.Y (m + 4) =
        (1 + (M.Y (m + 4))⁻¹) ^ pair (M.c m) (M.c (m + 4)) ∧
      M.Y (m + 4) * M.Y (m + 6) / M.Y (m + 5) =
        (1 + (M.Y (m + 5))⁻¹) ^ pair (M.c m) (M.c (m + 5)) := by
  rw [M.pair_add_one, M.pair_add_two, M.pair_add_four, M.pair_add_five]
  simp only [zpow_neg_one, zpow_one]
  rw [inv_eq_one_div (1 + (M.Y (m + 1))⁻¹), inv_eq_one_div (1 + (M.Y (m + 2))⁻¹)]
  exact ⟨M.jump_one m, M.jump_two m, M.jump_four m, M.jump_five m⟩

end ThreeStateModel

/-! ### P7. The pentagon across the wall -/

section Wall

variable {K : Type*} [Field K] {f : ZMod 5 → K}

/-- Ray of the class `γ₊ − γ₋` (`(−1, 1)`): `x ↦ x/(1 + x/y)`, `y ↦ y/(1 + x/y)`. -/
theorem ddp_plus_sub_minus (p : K × K) :
    ddp (-1, 1) p = (p.1 / (1 + p.1 * p.2⁻¹), p.2 / (1 + p.1 * p.2⁻¹)) := by
  simp [ddp, chi, pair, div_eq_mul_inv]

theorem wall_f1 (hf : ∀ n, f n * f (n + 1) = 1 + f (n + 3)) (h0 : f 0 ≠ 0) :
    f 1 = (1 + f 3) / f 0 := by
  rw [eq_div_iff h0, mul_comm]; simpa using hf 0

/-- `f₂ = (1 + f₀)/f₃`.

Companion paper on the cubic oscillator: the pentagon across the wall, proof -/
theorem wall_f2 (hf : ∀ n, f n * f (n + 1) = 1 + f (n + 3)) (h3 : f 3 ≠ 0) :
    f 2 = (1 + f 0) / f 3 := by
  have h := hf 2
  rw [show (2 : ZMod 5) + 1 = 3 by decide, show (2 : ZMod 5) + 3 = 0 by decide] at h
  rw [eq_div_iff h3, h]

/-- `f₄ = (1 + f₀ + f₃)/(f₀f₃)`.

Companion paper on the cubic oscillator: the pentagon across the wall, proof -/
theorem wall_f4 (hf : ∀ n, f n * f (n + 1) = 1 + f (n + 3)) (h0 : f 0 ≠ 0) (h3 : f 3 ≠ 0) :
    f 4 = (1 + f 0 + f 3) / (f 0 * f 3) := by
  have h := hf 3
  rw [show (3 : ZMod 5) + 1 = 4 by decide, show (3 : ZMod 5) + 3 = 1 by decide,
    wall_f1 hf h0] at h
  rw [eq_div_iff (mul_ne_zero h0 h3)]
  have : f 3 * f 4 * f 0 = (1 + (1 + f 3) / f 0) * f 0 := by rw [h]
  rw [add_mul, div_mul_cancel₀ _ h0] at this
  linear_combination this

/-- **The wall map on the cluster variables**: `𝔖(f₀, f₃) = (1/f₄, 1/f₂)`.

Companion paper on the cubic oscillator: the pentagon across the wall (a) -/
theorem wallS_cluster (hf : ∀ n, f n * f (n + 1) = 1 + f (n + 3)) (hne : ∀ n, f n ≠ 0) :
    wallS (f 0, f 3) = ((f 4)⁻¹, (f 2)⁻¹) := by
  have h0 := hne 0; have h3 := hne 3
  have h4 := hne 4; have h2 := hne 2
  rw [wall_f4 hf h0 h3] at h4 ⊢
  rw [wall_f2 hf h3] at h2 ⊢
  have h41 : 1 + f 0 + f 3 ≠ 0 := by intro h; apply h4; rw [h, zero_div]
  have h21 : 1 + f 0 ≠ 0 := by intro h; apply h2; rw [h, zero_div]
  simp only [wallS, inv_div]

/-- Two-state chamber, first ray (class `−γ₋`): `(f₀, f₃) ↦ (f₀, 1/f₂)`, i.e. the cluster variables
`(f₂, f₀)`.

Companion paper on the cubic oscillator: the pentagon across the wall (b) -/
theorem two_state_step₁ (hf : ∀ n, f n * f (n + 1) = 1 + f (n + 3)) (hne : ∀ n, f n ≠ 0) :
    ddp (-1, 0) (f 0, f 3) = (f 0, (f 2)⁻¹) := by
  rw [ddp_neg_minus, wall_f2 hf (hne 3), inv_div]

/-- Two-state chamber, second ray (class `γ₊`): `(f₀, 1/f₂) ↦ (1/f₄, 1/f₂)`, the cluster variables
`(f₄, f₂)`.

Companion paper on the cubic oscillator: the pentagon across the wall (b) -/
theorem two_state_step₂ (hf : ∀ n, f n * f (n + 1) = 1 + f (n + 3)) (hne : ∀ n, f n ≠ 0) :
    ddp (0, 1) (f 0, (f 2)⁻¹) = ((f 4)⁻¹, (f 2)⁻¹) := by
  rw [ddp_plus, inv_inv]
  have h := hf 4
  rw [show (4 : ZMod 5) + 1 = 0 by decide, show (4 : ZMod 5) + 3 = 2 by decide] at h
  have h4 := hne 4; have h0 := hne 0
  simp only [Prod.mk.injEq, and_true]
  rw [← h]; field_simp

/-- Three-state chamber, first ray (class `γ₊`): `(f₀, f₃) ↦ (f₃/f₁, f₃)`, the cluster variables
`(f₃, f₁) = (e^{𝒱(γ₊)}, e^{𝒱(γ₊ − γ₋)})`.

Companion paper on the cubic oscillator: the pentagon across the wall (c) -/
theorem three_state_step₁ (hf : ∀ n, f n * f (n + 1) = 1 + f (n + 3)) (hne : ∀ n, f n ≠ 0) :
    ddp (0, 1) (f 0, f 3) = (f 3 / f 1, f 3) := by
  rw [ddp_plus]
  have h := hf 0
  rw [zero_add, zero_add] at h
  have h1 := hne 1; have h3 := hne 3; have h0 := hne 0
  simp only [Prod.mk.injEq, and_true]
  have e : 1 + (f 3)⁻¹ = f 0 * f 1 / f 3 := by rw [h]; field_simp; ring
  rw [e]; field_simp

/-- Three-state chamber, second ray (class `γ₊ − γ₋`): `(f₃/f₁, f₃) ↦ (1/f₄, f₁/f₄)`, the
cluster variables `(f₁, f₄) = (e^{𝒱(γ₊ − γ₋)}, e^{𝒱(−γ₋)})`.

Companion paper on the cubic oscillator: the pentagon across the wall (c) -/
theorem three_state_step₂ (hf : ∀ n, f n * f (n + 1) = 1 + f (n + 3)) (hne : ∀ n, f n ≠ 0) :
    ddp (-1, 1) (f 3 / f 1, f 3) = ((f 4)⁻¹, f 1 / f 4) := by
  rw [ddp_plus_sub_minus]
  have h := hf 3
  rw [show (3 : ZMod 5) + 1 = 4 by decide, show (3 : ZMod 5) + 3 = 1 by decide] at h
  have h1 := hne 1; have h3 := hne 3; have h4 := hne 4
  have e : 1 + f 3 / f 1 * (f 3)⁻¹ = f 3 * f 4 / f 1 := by rw [h]; field_simp; ring
  simp only [e, Prod.mk.injEq]
  constructor <;> field_simp

/-- Three-state chamber, third ray (class `−γ₋`): `(1/f₄, f₁/f₄) ↦ (1/f₄, 1/f₂)`, the cluster variables
`(f₄, f₂)`.

Companion paper on the cubic oscillator: the pentagon across the wall (c) -/
theorem three_state_step₃ (hf : ∀ n, f n * f (n + 1) = 1 + f (n + 3)) (hne : ∀ n, f n ≠ 0) :
    ddp (-1, 0) ((f 4)⁻¹, f 1 / f 4) = ((f 4)⁻¹, (f 2)⁻¹) := by
  rw [ddp_neg_minus]
  have h := hf 1
  rw [show (1 : ZMod 5) + 1 = 2 by decide, show (1 : ZMod 5) + 3 = 4 by decide] at h
  have h1 := hne 1; have h2 := hne 2; have h4 := hne 4
  have e : 1 + (f 4)⁻¹ = f 1 * f 2 / f 4 := by rw [h]; field_simp; ring
  simp only [e, Prod.mk.injEq, true_and]
  field_simp

/-- **The jump on the wall** (the wall jump): `y₊ = y₋/(1 + x₋)` and
`x₊ = x₋/(1 + 1/y₋ + x₋/y₋)`.

Companion paper on the cubic oscillator: the Stokes data on a wall (iv) -/
theorem wallS_eq_jump {x y : K} (hy : y ≠ 0) :
    wallS (x, y) = (x / (1 + y⁻¹ + x * y⁻¹), y / (1 + x)) := by
  simp only [wallS, Prod.mk.injEq, and_true]
  rw [show 1 + y⁻¹ + x * y⁻¹ = (1 + x + y) / y by field_simp; ring, div_div_eq_mul_div]

/-- The same jump written with the value of `y` from the side `A + 0`:
`x₊ = x₋/(1 + 1/y₊)`.

Companion paper on the cubic oscillator: the Stokes data on a wall (iv) -/
theorem wallS_eq_jump' {x y : K} (hy : y ≠ 0) :
    wallS (x, y) = (x / (1 + (y / (1 + x))⁻¹), y / (1 + x)) := by
  rw [wallS_eq_jump hy, inv_div]
  simp only [Prod.mk.injEq, and_true]
  congr 1
  field_simp; ring

/-- **The jump on the wall is not the sum over the active classes** (correction to
`conj:jumps`): with all Voros symbols on the side `A − 0`, the product of the single-class
factors `(1 + e^{−𝒱(γ₊)})(1 + e^{−𝒱(γ₊ − γ₋)})` has the extra term
`e^{−𝒱(2γ₊ − γ₋)} = x y⁻²`, so it differs from the composed jump `1 + y⁻¹ + x y⁻¹`.

Companion paper on the cubic oscillator: the Stokes data on a wall, remark after it -/
theorem naive_sum_ne {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    (1 + y⁻¹) * (1 + x * y⁻¹) = 1 + y⁻¹ + x * y⁻¹ + x * y⁻¹ ^ 2 ∧
      (1 + y⁻¹) * (1 + x * y⁻¹) ≠ 1 + y⁻¹ + x * y⁻¹ := by
  refine ⟨by ring, fun h => ?_⟩
  have : x * y⁻¹ ^ 2 = 0 := by linear_combination h
  exact mul_ne_zero hx (pow_ne_zero 2 (inv_ne_zero hy)) this

/-- **The two paths around the pentagon**: the clusters `(f_n, f_{n+3})`, `n ∈ ℤ/5`, form a
5-cycle under `n ↦ n + 3`; the three-state path `0 → 3 → 1 → 4` and the two-state path
`0 → 2 → 4` (steps `n ↦ n + 2 = n − 3`) are the two arcs between `0` and `4`.

Companion paper on the cubic oscillator: the pentagon across the wall, last paragraph -/
theorem pentagon_arcs :
    ((0 : ZMod 5) + 3 = 3 ∧ (3 : ZMod 5) + 3 = 1 ∧ (1 : ZMod 5) + 3 = 4) ∧
      ((0 : ZMod 5) + 2 = 2 ∧ (2 : ZMod 5) + 2 = 4) ∧ (∀ n : ZMod 5, n + 3 + 2 = n) ∧
        (Finset.range 5).image (fun k : ℕ => (3 * k : ZMod 5)) = Finset.univ := by
  decide

end Wall

/-! ### P8. The triangulations of the pentagon -/

/-- The WKB triangulation on `(ψ_n, ψ_{n+1})`: `{e(3n, 3n+2), e(3n, 3n+3)}`, vertices in `ℤ/5`.

Companion paper on the cubic oscillator: triangulations and windows in the three-state chamber (a) -/
def tri (n : ZMod 5) : Finset (Sym2 (ZMod 5)) := {s(3 * n, 3 * n + 2), s(3 * n, 3 * n + 3)}

theorem tri_zero : tri 0 = {s(0, 2), s(0, 3)} := by decide

/-- `e₀₂` is an edge of `T_n` exactly for `n ≡ 0, 4 (mod 5)`.

Companion paper on the cubic oscillator: triangulations and windows in the three-state chamber (b) -/
theorem e02_mem_tri (n : ZMod 5) : s(0, 2) ∈ tri n ↔ n = 0 ∨ n = 4 := by
  revert n; decide

/-- `T_{n+1}` is a flip of `T_n`: they share exactly one edge.

Companion paper on the cubic oscillator: triangulations and windows in the three-state chamber (a) -/
theorem tri_flip (n : ZMod 5) : (tri n ∩ tri (n + 1)).card = 1 ∧ tri n ≠ tri (n + 1) := by
  revert n; decide

/-- `T_{n+3} = T_n − 1` (labels shifted by `−1`).

Companion paper on the cubic oscillator: triangulations and windows in the three-state chamber, proof -/
theorem tri_add_three (n : ZMod 5) : tri (n + 3) = (tri n).image (Sym2.map (· - 1)) := by
  revert n; decide

/-- `between a b x`: `x` lies strictly between `a` and `b` going around the pentagon in the
positive direction. -/
def between (a b x : ZMod 5) : Prop := 0 < (x - a).val ∧ (x - a).val < (b - a).val

instance (a b x : ZMod 5) : Decidable (between a b x) := by unfold between; infer_instance

/-- The chords `{a, b}` and `{c, d}` of the pentagon cross (interleaved endpoints). -/
def Cross (a b c d : ZMod 5) : Prop :=
  (between a b c ∧ between b a d) ∨ (between a b d ∧ between b a c)

instance (a b c d : ZMod 5) : Decidable (Cross a b c d) := by unfold Cross; infer_instance

/-- The diagonals of the pentagon are the chords `{j − 1, j + 1}` (cutting off `j`). -/
theorem diagonal_iff (a b : ZMod 5) :
    (a ≠ b ∧ b ≠ a + 1 ∧ a ≠ b + 1) ↔ ∃ j : ZMod 5, s(a, b) = s(j - 1, j + 1) := by
  revert a b; decide

/-- **The triangulations of the pentagon are the five `T_n`**: two distinct diagonals do not
cross if and only if they form some `T_n`.

Companion paper on the cubic oscillator: triangulations and windows in the three-state chamber, proof -/
theorem triangulations_eq (j j' : ZMod 5) (h : j ≠ j') :
    ¬ Cross (j - 1) (j + 1) (j' - 1) (j' + 1) ↔
      ∃ n : ZMod 5, ({s(j - 1, j + 1), s(j' - 1, j' + 1)} : Finset (Sym2 (ZMod 5))) = tri n := by
  revert j j'; decide

/-- **The only triangulation invariant under `k ↦ −k`** (complex conjugation at the base point)
is `T₀ = {e₀₂, e₀₃}`.

Companion paper on the cubic oscillator: triangulations and windows in the three-state chamber, proof -/
theorem tri_neg_invariant (n : ZMod 5) : (tri n).image (Sym2.map Neg.neg) = tri n ↔ n = 0 := by
  revert n; decide

end K3Atoms.DetThreeState
