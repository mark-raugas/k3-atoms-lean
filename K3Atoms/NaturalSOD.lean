module

public import Mathlib
public import K3Atoms.CubicKTheory

/-!
# The natural decomposition of the cubic fourfold (Prop. `prop:natural-sod`)

Formalises, in arXiv:2608.12191 (v3), the finite-dimensional content of
Prop. `prop:natural-sod` (v3: prop:natural-sod, l. 2624): part (2) completely, given the inputs
listed under Implementation notes; part (3)'s slope inequalities completely (they are explicit
trigonometric expressions); part (1) only as an interface.

## Main definitions

* `Coh`: `H•(X; ℂ)`, ambient plus primitive classes;
* `FourfoldData`, `SectorData`: the cited inputs, as hypotheses;
* `FourfoldData.L`: the three functionals cutting out `𝒜₀(θ)`;
* `zeta3`, `slope`: `ζ₃` and the phase slope `c_u`.

## Main results

* `L_surjective`, `finrank_ker_L`: the three functionals `[Γ̂ChO, −)`, `[Γ̂ChO(1), −)`,
  `[−, Γ̂ChO(−1))` are independent (values `(1,0,0), (6,1,0), (0,0,1)`), joint kernel of
  dimension `24`;
* `ku_mem_ker`: `Γ̂Ch E` lies in it for `E ∈ Ku(X)` (via `serre_O_neg_one`:
  `χ(E, O(−1)) = χ(O(2), E)`);
* `ker_L_eq`, `finrank_ker_Lamb`: the kernel is (a 2-dimensional ambient part) ⊕ (all 22
  primitive classes), matching the Jordan block + primitive description of the `0`-eigenspace
  (v3: l. 2349–2354);
* `slope_9`, `slope_9z`, `slope_9z2`, `slopes`, `slope_9_lt_9z2_iff`: the phase slopes
  `c_u = −Im(u e^{−iθ})/π` (v3: l. 2507) are `9 sin θ/π`, `−9 sin(2π/3 − θ)/π`,
  `9 sin(π/3 − θ)/π`, with `c_{9ζ₃} < 0 < c₉ < c_{9ζ₃²}` on `(0, π/6)`, the last inequality
  exactly when `θ < π/6`;
* `natural_sod_two`: part (2): `𝒜₀(θ)` is the joint kernel, of dimension 24, and contains
  `Γ̂Ch E` for `E ∈ Ku(X)`;
* `order_semiorth`, `serre_O_two`: the numerical semiorthogonality of
  `⟨O(−1), Ku(X), O, O(1)⟩` (`χ(later, earlier) = 0`) and `O(−1) = O(2) ⊗ ω_X`.

## Implementation notes

**Model.** `H•(X; ℂ)` of a smooth cubic fourfold is `Coh = ℂ⁵ × ℂ²²`: the ambient classes
`1, h, h², h³, h⁴` and the primitive part `H⁴_prim` (Betti numbers `1, 0, 1, 0, 23, 0, 1, 0, 1`,
Hodge numbers of `H⁴`: `0, 1, 21, 1, 0`; `betti_sum`, `finrank_Coh`). `FourfoldData` carries the
objects (with `O(k)`, twists, `Ku(X)`), `χ`, the map `Γ̂Ch`, and the pairing `[·,·)` of
eq. `eq:ggi-pairing` as an arbitrary bilinear form, with the **cited inputs as hypotheses**:

* `hrr`: `[Γ̂Ch E, Γ̂Ch F) = χ(E, F)` (HRR in the form of [GGI]) (v3: l. 2618–2621);
* `chi_O`: `χ(O(j), O(k))` is the HRR integral `chi4` (with the Todd class `todd4`, itself
  checked in `CubicKTheory.todd4_spec`);
* `ku_orth`: `E ∈ Ku(X) = ⟨O, O(1), O(2)⟩^⊥` gives `χ(O(k), E) = 0`, `k = 0, 1, 2`;
* `serre`, `chi_tw`, `tw_O`, `tw_tw`, `tw_zero`: Serre duality `χ(E, F) = χ(F, E(−3))`
  (`S = (−) ⊗ O(−3)[4]`, even dimension) and twisting;
* `gch_O_amb`, `prim_orth`: `Γ̂Ch O(k)` is ambient, and primitive classes are `[·,·)`-orthogonal
  to ambient ones on both sides.

`SectorData` adds the asymptotic inputs of the proof as hypotheses: the spaces `𝒜_u(θ)`, with
`dim 𝒜₀(θ) = 24` ([SS, Lemma 3.5]: dimension = multiplicity) (v3: l. 2570–2577), part (1)
(`Γ̂Ch O(k) ∈ 𝒜_{9ζ₃^{−k}}(θ)`, from Gamma conjecture I, the Stokes analysis and
Lemma `lem:z3-symmetry`), and the asymptotic orthogonality `[α, β) = 0` for `α ∈ 𝒜_u(θ)`,
`β ∈ 𝒜_{u'}(θ)`, `c_u > c_{u'}` (v3: l. 2702–2710).

The hypotheses are jointly satisfiable: `natural_sod_two_consistent` (in
`K3Atoms.NaturalSODModel`).

Not formalised: the analytic content of part (1) and of the orthogonality, that `𝒜_u(θ)` are
lines for `u ≠ 0`, and the categorical statement that moving the last factor of a
semiorthogonal decomposition to the front by the Serre functor gives one (all cited/standard).

## References

* arXiv:2608.12191 (v3), Prop. `prop:natural-sod`
* [GGI]
* [SS, Lemma 3.5]
-/

@[expose] public section

namespace K3Atoms.NaturalSOD

open Module Complex K3Atoms.CubicKTheory

/-! ### The cohomology of a smooth cubic fourfold -/

/-- Betti numbers `b₀, …, b₈` of a smooth cubic fourfold.

v3: beyond (cf. l. 2347–2354) -/
def betti : Fin 9 → ℕ := ![1, 0, 1, 0, 23, 0, 1, 0, 1]

/-- Hodge numbers `h^{4,0}, h^{3,1}, h^{2,2}, h^{1,3}, h^{0,4}` of a smooth cubic fourfold. -/
def hodgeMiddle : Fin 5 → ℕ := ![0, 1, 21, 1, 0]

/-- **`b₄ = 23 = 1 + 21 + 1`, `dim H•(X) = 27`, primitive part of dimension `22`**, so the
eigenvalue `0` of `c₁ ⋆` has multiplicity `27 − 3 = 24`.

v3: l. 2348–2354 -/
theorem betti_sum : betti 4 = ∑ q, hodgeMiddle q ∧ ∑ i, betti i = 27 ∧ betti 4 - 1 = 22 ∧
    ∑ i, betti i - 3 = 24 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [betti, hodgeMiddle, Fin.sum_univ_succ]

/-- `H•(X; ℂ)` = ambient classes `⟨1, h, h², h³, h⁴⟩` ⊕ primitive part `H⁴_prim`. -/
abbrev Coh : Type := (Fin 5 → ℂ) × (Fin 22 → ℂ)

/-- `dim H•(X; ℂ) = 27`. -/
theorem finrank_Coh : finrank ℂ Coh = 27 := by simp

/-- The data of a smooth cubic fourfold used in Prop. `prop:natural-sod`(2), with the cited
inputs (HRR, Serre duality, the definition of `Ku(X)`, ambient/primitive orthogonality) as
hypotheses; see the module docstring.

v3: prop:natural-sod, l. 2624
v3-note: HRR `[Γ̂Ch E, Γ̂Ch F) = χ(E,F)`, Serre duality, `Ku(X) ⊂ ⟨O,O(1),O(2)⟩^⊥` and the
ambient/primitive orthogonality are hypotheses (cited), not proved. -/
structure FourfoldData where
  /-- Objects of `D^b(X)`. -/
  Obj : Type
  /-- The line bundles `O(k)`. -/
  O : ℤ → Obj
  /-- Twist by `O(k)`. -/
  tw : ℤ → Obj → Obj
  /-- Membership in the Kuznetsov component. -/
  Ku : Obj → Prop
  /-- The Euler pairing `χ(E, F)`. -/
  chi : Obj → Obj → ℤ
  /-- `Γ̂_X Ch E`. -/
  gch : Obj → Coh
  /-- The pairing `[α, β)` of eq. `eq:ggi-pairing`. -/
  pair : Coh →ₗ[ℂ] Coh →ₗ[ℂ] ℂ
  /-- HRR for the pairing (cited, [GGI]). -/
  hrr : ∀ E F, pair (gch E) (gch F) = chi E F
  /-- HRR on line bundles: the integral `chi4` with `td_X = todd4`. -/
  chi_O : ∀ j k : ℤ, (chi (O j) (O k) : ℚ) = chi4 (chO4 j) (chO4 k)
  /-- `Ku(X) = ⟨O, O(1), O(2)⟩^⊥` implies `χ(O(k), E) = 0`. -/
  ku_orth : ∀ E, Ku E → ∀ k : ℤ, k ∈ ({0, 1, 2} : Finset ℤ) → chi (O k) E = 0
  tw_O : ∀ k j, tw k (O j) = O (j + k)
  tw_tw : ∀ k l E, tw k (tw l E) = tw (k + l) E
  tw_zero : ∀ E, tw 0 E = E
  /-- Twisting preserves `χ`. -/
  chi_tw : ∀ k E F, chi (tw k E) (tw k F) = chi E F
  /-- Serre duality, `S = (−) ⊗ O(−3)[4]`. -/
  serre : ∀ E F, chi E F = chi F (tw (-3) E)
  /-- `Γ̂Ch O(k)` is an ambient class. -/
  gch_O_amb : ∀ k, (gch (O k)).2 = 0
  /-- Primitive classes are orthogonal to ambient classes, on both sides. -/
  prim_orth : ∀ a p, pair (a, 0) (0, p) = 0 ∧ pair (0, p) (a, 0) = 0

namespace FourfoldData

variable (D : FourfoldData)

/-- **Serre duality for `O(−1)`:** `χ(E, O(−1)) = χ(O(2), E)`.

v3: l. 2720–2721 -/
theorem serre_O_neg_one (E : D.Obj) : D.chi E (D.O (-1)) = D.chi (D.O 2) E := by
  rw [D.serre, ← D.chi_tw 3, D.tw_O, D.tw_tw]
  norm_num [D.tw_zero]

/-- `S(O(2)) = O(2) ⊗ O(−3) = O(−1)` (up to the shift `[4]`).

v3: l. 2727–2728 -/
theorem serre_O_two : D.tw (-3) (D.O 2) = D.O (-1) := by
  rw [D.tw_O]; norm_num

theorem pair_O (j k : ℤ) :
    D.pair (D.gch (D.O j)) (D.gch (D.O k)) = ((chi4 (chO4 j) (chO4 k) : ℚ) : ℂ) := by
  rw [D.hrr, ← D.chi_O]; push_cast; rfl

/-- The three functionals `[Γ̂ChO, −)`, `[Γ̂ChO(1), −)`, `[−, Γ̂ChO(−1))`. -/
noncomputable def L : Coh →ₗ[ℂ] (Fin 3 → ℂ) :=
  LinearMap.pi ![D.pair (D.gch (D.O 0)), D.pair (D.gch (D.O 1)), D.pair.flip (D.gch (D.O (-1)))]

theorem L_apply (v : Coh) :
    D.L v = ![D.pair (D.gch (D.O 0)) v, D.pair (D.gch (D.O 1)) v, D.pair v (D.gch (D.O (-1)))] := by
  ext i; fin_cases i <;> rfl

/-- **The unit-triangular values:** `L(Γ̂ChO) = (1,0,0)`, `L(Γ̂ChO(1)) = (6,1,0)`,
`L(Γ̂ChO(−1)) = (0,0,1)`.

v3: l. 2714–2718 -/
theorem L_values :
    D.L (D.gch (D.O 0)) = ![1, 0, 0] ∧ D.L (D.gch (D.O 1)) = ![6, 1, 0] ∧
      D.L (D.gch (D.O (-1))) = ![0, 0, 1] := by
  simp only [L_apply, pair_O]
  refine ⟨?_, ?_, ?_⟩ <;> ext i <;> fin_cases i <;>
    simp [chO4, chi4_cls] <;> norm_num

/-- **The three functionals are linearly independent:** `L` is onto `ℂ³`.

v3: l. 2714–2718 -/
theorem L_surjective : Function.Surjective D.L := by
  obtain ⟨h0, h1, h2⟩ := D.L_values
  intro w
  refine ⟨(w 0 - 6 * w 1) • D.gch (D.O 0) + w 1 • D.gch (D.O 1) + w 2 • D.gch (D.O (-1)), ?_⟩
  simp only [map_add, map_smul, h0, h1, h2]
  ext i; fin_cases i <;> simp; ring

/-- **The joint kernel has dimension `27 − 3 = 24`.**

v3: l. 2718–2719 -/
theorem finrank_ker_L : finrank ℂ (LinearMap.ker D.L) = 24 := by
  have h := LinearMap.finrank_range_add_finrank_ker D.L
  rw [LinearMap.range_eq_top.mpr D.L_surjective, finrank_top, finrank_Coh] at h
  simp at h
  omega

/-- **`Γ̂Ch E` is in the joint kernel for `E ∈ Ku(X)`:** `χ(O, E) = χ(O(1), E) = 0` and
`χ(E, O(−1)) = χ(O(2), E) = 0`.

v3: l. 2719–2721 -/
theorem ku_mem_ker (E : D.Obj) (hE : D.Ku E) : D.gch E ∈ LinearMap.ker D.L := by
  rw [LinearMap.mem_ker, L_apply, D.hrr, D.hrr, D.hrr, D.serre_O_neg_one,
    D.ku_orth E hE 0 (by simp), D.ku_orth E hE 1 (by simp), D.ku_orth E hE 2 (by simp)]
  ext i; fin_cases i <;> simp

/-- `L` on ambient classes. -/
noncomputable def Lamb : (Fin 5 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ) := D.L ∘ₗ LinearMap.inl ℂ _ _

theorem gch_O_eq (k : ℤ) : D.gch (D.O k) = ((D.gch (D.O k)).1, 0) :=
  Prod.ext rfl (D.gch_O_amb k)

/-- Primitive classes are in the joint kernel. -/
theorem prim_mem_ker (p : Fin 22 → ℂ) : ((0 : Fin 5 → ℂ), p) ∈ LinearMap.ker D.L := by
  rw [LinearMap.mem_ker, L_apply, D.gch_O_eq 0, D.gch_O_eq 1, D.gch_O_eq (-1),
    (D.prim_orth _ p).1, (D.prim_orth _ p).1, (D.prim_orth _ p).2]
  ext i; fin_cases i <;> simp

theorem Lamb_surjective : Function.Surjective D.Lamb := by
  intro w
  obtain ⟨v, hv⟩ := D.L_surjective w
  refine ⟨v.1, ?_⟩
  have hp := D.prim_mem_ker v.2
  rw [LinearMap.mem_ker] at hp
  have : v = (v.1, 0) + (0, v.2) := by simp
  rw [this, map_add, hp, add_zero] at hv
  exact hv

/-- **The ambient part of the joint kernel has dimension `5 − 3 = 2`** (the Jordan block of the
eigenvalue `0` on ambient classes).

v3: l. 2349–2354 -/
theorem finrank_ker_Lamb : finrank ℂ (LinearMap.ker D.Lamb) = 2 := by
  have h := LinearMap.finrank_range_add_finrank_ker D.Lamb
  rw [LinearMap.range_eq_top.mpr D.Lamb_surjective, finrank_top] at h
  simp at h
  omega

/-- **The joint kernel = (2-dimensional ambient part) ⊕ (the 22-dimensional primitive part).**

v3: l. 2349–2354 -/
theorem ker_L_eq : LinearMap.ker D.L =
    (LinearMap.ker D.Lamb).map (LinearMap.inl ℂ _ _) ⊔ LinearMap.range (LinearMap.inr ℂ _ _) := by
  apply le_antisymm
  · intro v hv
    have hsplit : v = (v.1, 0) + (0, v.2) := by simp
    rw [hsplit]
    refine Submodule.add_mem_sup ⟨v.1, ?_, rfl⟩ ⟨v.2, rfl⟩
    change D.L (v.1, 0) = 0
    rw [LinearMap.mem_ker] at hv
    have hp := D.prim_mem_ker v.2
    rw [LinearMap.mem_ker] at hp
    rw [hsplit, map_add, hp, add_zero] at hv
    exact hv
  · refine sup_le ?_ ?_
    · rintro _ ⟨a, ha, rfl⟩
      exact ha
    · rintro _ ⟨p, rfl⟩
      exact D.prim_mem_ker p

/-- **Numerical semiorthogonality of `⟨O(−1), Ku(X), O, O(1)⟩`:** `χ(later, earlier) = 0`.

v3: l. 2638–2647 -/
theorem order_semiorth :
    D.chi (D.O 0) (D.O (-1)) = 0 ∧ D.chi (D.O 1) (D.O (-1)) = 0 ∧ D.chi (D.O 1) (D.O 0) = 0 ∧
      ∀ E, D.Ku E → D.chi E (D.O (-1)) = 0 ∧ D.chi (D.O 0) E = 0 ∧ D.chi (D.O 1) E = 0 := by
  have h : ∀ j k : ℤ, chi4 (chO4 j) (chO4 k) = 0 → D.chi (D.O j) (D.O k) = 0 := by
    intro j k hjk
    exact_mod_cast (D.chi_O j k).trans hjk
  refine ⟨h _ _ ?_, h _ _ ?_, h _ _ ?_, fun E hE ↦ ⟨?_, D.ku_orth E hE 0 (by simp),
    D.ku_orth E hE 1 (by simp)⟩⟩
  · simp only [chO4, chi4_cls]; norm_num
  · simp only [chO4, chi4_cls]; norm_num
  · simp only [chO4, chi4_cls]; norm_num
  · rw [D.serre_O_neg_one]; exact D.ku_orth E hE 2 (by simp)

end FourfoldData

/-! ### Phase slopes -/

/-- `ζ₃ = e^{2πi/3}`. -/
noncomputable def zeta3 : ℂ := cexp (↑(2 * Real.pi / 3) * I)

/-- The phase slope `c_u = −Im(u e^{−iθ})/π`.

v3: l. 2507 -/
noncomputable def slope (θ : ℝ) (u : ℂ) : ℝ := -(u * cexp (↑(-θ) * I)).im / Real.pi

theorem slope_zero (θ : ℝ) : slope θ 0 = 0 := by simp [slope]

theorem im_nine_exp (x : ℝ) : ((9 : ℂ) * cexp (↑x * I)).im = 9 * Real.sin x := by
  simp [Complex.mul_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]

/-- **`π c₉ = 9 sin θ`.**

v3: l. 2725 -/
theorem slope_9 (θ : ℝ) : slope θ 9 = 9 * Real.sin θ / Real.pi := by
  rw [slope, im_nine_exp, Real.sin_neg]; ring

/-- **`π c_{9ζ₃} = −9 sin(2π/3 − θ)`.**

v3: l. 2724 -/
theorem slope_9z (θ : ℝ) :
    slope θ (9 * zeta3) = -(9 * Real.sin (2 * Real.pi / 3 - θ)) / Real.pi := by
  rw [slope, zeta3, mul_assoc, ← Complex.exp_add, ← add_mul, ← Complex.ofReal_add, im_nine_exp]
  ring_nf

/-- **`π c_{9ζ₃²} = 9 sin(π/3 − θ)`.**

v3: l. 2725–2726 -/
theorem slope_9z2 (θ : ℝ) : slope θ (9 * zeta3 ^ 2) = 9 * Real.sin (Real.pi / 3 - θ) / Real.pi := by
  rw [slope, zeta3, ← Complex.exp_natCast_mul, mul_assoc, ← Complex.exp_add]
  have : ((2 : ℕ) : ℂ) * (↑(2 * Real.pi / 3) * I) + ↑(-θ) * I
      = ↑((Real.pi / 3 - θ) + Real.pi) * I := by push_cast; ring
  rw [this, im_nine_exp, Real.sin_add_pi]; ring

/-- **Part (3):** `c_{9ζ₃} < 0 < c₉ < c_{9ζ₃²}` for `0 < θ < π/6`.

v3: prop:natural-sod, l. 2624; l. 2638; l. 2724–2726 -/
theorem slopes {θ : ℝ} (h0 : 0 < θ) (h1 : θ < Real.pi / 6) :
    slope θ (9 * zeta3) < slope θ 0 ∧ slope θ 0 < slope θ 9 ∧
      slope θ 9 < slope θ (9 * zeta3 ^ 2) := by
  have hπ := Real.pi_pos
  rw [slope_zero, slope_9, slope_9z, slope_9z2]
  refine ⟨?_, ?_, ?_⟩
  · have : 0 < Real.sin (2 * Real.pi / 3 - θ) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    apply div_neg_of_neg_of_pos (by linarith) hπ
  · have : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi h0 (by linarith)
    positivity
  · apply div_lt_div_of_pos_right _ hπ
    have := Real.sin_lt_sin_of_lt_of_le_pi_div_two (x := θ) (y := Real.pi / 3 - θ)
      (by linarith) (by linarith) (by linarith)
    linarith

/-- **`c_{9ζ₃²} > c₉` exactly when `θ < π/6`** (for `0 < θ < π/2`).

v3: l. 2725–2726 -/
theorem slope_9_lt_9z2_iff {θ : ℝ} (h0 : 0 < θ) (h1 : θ < Real.pi / 2) :
    slope θ 9 < slope θ (9 * zeta3 ^ 2) ↔ θ < Real.pi / 6 := by
  have hπ := Real.pi_pos
  rw [slope_9, slope_9z2, div_lt_div_iff_of_pos_right hπ, mul_lt_mul_iff_of_pos_left (by norm_num),
    Real.strictMonoOn_sin.lt_iff_lt ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩]
  constructor <;> intro h <;> linarith

/-! ### Part (2) -/

/-- The asymptotic inputs of Prop. `prop:natural-sod` at a direction `θ`, as hypotheses: the
spaces `𝒜_u(θ)`, `dim 𝒜₀(θ) = 24` ([SS, Lemma 3.5]), part (1) (Gamma conjecture I, Stokes
analysis, Lemma `lem:z3-symmetry`), and the asymptotic orthogonality of the sectors.

v3: prop:natural-sod, l. 2624; l. 2570–2577; l. 2702–2710
v3-note: part (1) and the orthogonality `[α,β) = 0` for `c_u > c_{u'}` (asymptotic analysis)
are hypotheses, not proved. -/
structure SectorData (D : FourfoldData) (θ : ℝ) where
  /-- `𝒜_u(θ)`. -/
  A : ℂ → Submodule ℂ Coh
  /-- `dim 𝒜₀(θ)` = multiplicity of `0` = 24 ([SS, Lemma 3.5]). -/
  finrank_A0 : finrank ℂ (A 0) = 24
  /-- Part (1): `Γ̂ChO ∈ 𝒜₉(θ)`. -/
  line_9 : D.gch (D.O 0) ∈ A 9
  /-- Part (1): `Γ̂ChO(1) ∈ 𝒜_{9ζ₃²}(θ)`. -/
  line_9z2 : D.gch (D.O 1) ∈ A (9 * zeta3 ^ 2)
  /-- Part (1): `Γ̂ChO(−1) ∈ 𝒜_{9ζ₃}(θ)`. -/
  line_9z : D.gch (D.O (-1)) ∈ A (9 * zeta3)
  /-- Asymptotic orthogonality: `[α, β) = 0` for `α ∈ 𝒜_u(θ)`, `β ∈ 𝒜_{u'}(θ)`, `c_u > c_{u'}`. -/
  orth : ∀ u u', slope θ u' < slope θ u → ∀ α ∈ A u, ∀ β ∈ A u', D.pair α β = 0

/-- **Prop. `prop:natural-sod`(2):** for `0 < θ < π/6`, `𝒜₀(θ)` is the space of `v` with
`[Γ̂ChO, v) = [Γ̂ChO(1), v) = [v, Γ̂ChO(−1)) = 0`, it has dimension `24`, and it contains
`Γ̂Ch E` for every `E ∈ Ku(X)`.

v3: prop:natural-sod, l. 2624; l. 2631–2634; l. 2702–2710; l. 2710–2722
v3-note: from the hypotheses of `FourfoldData` (HRR, Serre duality) and `SectorData` (part (1),
`dim 𝒜₀ = 24`, asymptotic orthogonality); the slope inequalities are proved (`slopes`). -/
theorem natural_sod_two {D : FourfoldData} {θ : ℝ} (S : SectorData D θ) (h0 : 0 < θ)
    (h1 : θ < Real.pi / 6) :
    S.A 0 = LinearMap.ker D.L ∧ finrank ℂ (S.A 0) = 24 ∧ ∀ E, D.Ku E → D.gch E ∈ S.A 0 := by
  obtain ⟨s1, s2, s3⟩ := slopes h0 h1
  have hle : S.A 0 ≤ LinearMap.ker D.L := by
    intro v hv
    rw [LinearMap.mem_ker, D.L_apply,
      S.orth 9 0 s2 _ S.line_9 v hv,
      S.orth (9 * zeta3 ^ 2) 0 (s2.trans s3) _ S.line_9z2 v hv,
      S.orth 0 (9 * zeta3) s1 v hv _ S.line_9z]
    ext i; fin_cases i <;> simp
  have heq : S.A 0 = LinearMap.ker D.L :=
    Submodule.eq_of_le_of_finrank_eq hle (by rw [S.finrank_A0, D.finrank_ker_L])
  exact ⟨heq, S.finrank_A0, fun E hE ↦ heq ▸ D.ku_mem_ker E hE⟩

end K3Atoms.NaturalSOD
