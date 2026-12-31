module

public import Mathlib
public import K3Atoms.NaturalSOD

/-!
# The `A₂` lattice of the Kuznetsov component: the minimal coupled model

Supports the paragraph on the `A₂` lattice in Remark `rem:coupled-preview` of arXiv:2608.12191v4
(v3: beyond (cf. rem:coupled-preview, l. 2315); the paragraph is new in v4), together with the lattice algebra behind Lemma `lem:zero-sector` (v3: lem:zero-sector,
l. 2765).

For a cubic fourfold `X`, the classes `λ₁`, `λ₂` of [BLMS, Prop. and Def. 9.5] span the sublattice
`A₂ ⊂ K_num(A_X)`; on it the Euler form has Gram matrix `[[−2, 1], [1, −2]]` and the rotation
functor `Ψ = L_O ∘ (− ⊗ O(1))` acts by `Ψλ₁ = λ₂`, `Ψλ₂ = −λ₁ − λ₂` (both computed from
Hirzebruch–Riemann–Roch in `K3Atoms.CubicKTheory`). The remark reads this as the minimal *coupled*
two-class model, in contrast to the uncoupled middle block of §`sec:product`: the pairing is
symmetric (the skew part vanishes), there are no spherical classes, `Ψ` is the Coxeter element of
the root system `A₂` (of order 3), the induced action on `τ = Z(λ₂)/Z(λ₁)` is the Möbius map
`τ ↦ −(τ + 1)/τ`, whose fixed points are `ζ₃, ζ₃²`, the `Ψ`-equivariant charges are exactly
those with `Z(λ₂) = ζ₃ Z(λ₁)` (the relation for `ϖ` of Lemma `lem:zero-sector`(2)), and every
charge whose values on `λ₁`, `λ₂` are `ℝ`-independent has no walls inside `A₂`: two classes
with charges on the same open ray are positively proportional.

The lattice is modelled as `ℤ × ℤ`, `(a, b) ↦ aλ₁ + bλ₂`; charges are additive maps
`ℤ × ℤ →+ ℂ`.

## Main definitions

* `chi`: the Euler form `χ` on `A₂ = ℤλ₁ ⊕ ℤλ₂`;
* `lam1`, `lam2`, `Psi`, `PsiHom`: the basis and the action of `Ψ`;
* `refl1`, `refl2`: the reflections `sᵢ(v) = v − (v, λᵢ)λᵢ` for the Cartan form `(·,·) = −χ`;
* `mob`: the Möbius map `τ ↦ −(τ + 1)/τ`;
* `mkZ`: the charge with prescribed values on `λ₁`, `λ₂`;
* `emb`: `A₂ → K(X) ⊗ ℚ` through the Chern characters of `K3Atoms.CubicKTheory`.

## Main results

* `chi4_emb`, `Psi4_emb`: `chi` and `Psi` are the restrictions of the HRR form `chi4` and of
  `Psi4` (`K3Atoms.CubicKTheory`) to `A₂`;
* `chi_symm`, `chi_skew`: `χ` is symmetric, its skew part `χ(v, w) − χ(w, v)` vanishes;
* `chi_self`, `chi_self_le`, `chi_self_ne_two`: `χ(v, v) = −2(a² − ab + b²) ≤ −2` for `v ≠ 0`,
  so `−χ` is positive definite and no class is spherical;
* `chi_Psi`, `Psi_cube`, `Psi_ne_id`, `Psi_fixed`, `Psi_sum`: `Ψ` is an isometry of order 3
  without nonzero fixed vectors, `1 + Ψ + Ψ² = 0`;
* `refl1_refl1`, `chi_refl1`, `Psi_eq_refl1_refl2`, `Psi_sq_eq_refl2_refl1`: `Ψ = s₁ ∘ s₂`
  (and `Ψ² = Ψ⁻¹ = s₂ ∘ s₁`), the Coxeter element;
* `ratio_comp_Psi`: `(Z∘Ψ)(λ₂)/(Z∘Ψ)(λ₁) = mob τ` for `τ = Z(λ₂)/Z(λ₁)`;
* `zeta3_eq`, `mob_fixed_iff`, `sq_add_add_one_eq_zero_iff`, `mob_fixed_im_pos_iff`: the fixed
  points of `mob` are the roots `ζ₃`, `ζ₃²` of `τ² + τ + 1`, and `ζ₃` is the one in the upper
  half plane;
* `comp_Psi_eq_smul_iff`: `Z ∘ Ψ = ζ₃ Z ⟺ Z(λ₂) = ζ₃ Z(λ₁)`;
* `im_conj_mul_zeta3`, `orient_of_zeta3`: if `Z(λ₂) = ζ₃ Z(λ₁) ≠ 0` then
  `Im(conj Z(λ₁) · Z(λ₂)) = (√3/2)|Z(λ₁)|² > 0`;
* `no_walls`, `no_walls_of_zeta3`, `no_walls_blms`: if `Im(conj Z(λ₁) · Z(λ₂)) ≠ 0`, then
  `Z(w) ∈ ℝ_{>0} Z(v)` with `v ≠ 0` forces `m w = n v` for positive integers `m`, `n`.

## Implementation notes

The form `ϖ` of Lemma `lem:zero-sector` is not defined in Lean (it is the leading coefficient of
the quantum central charge); `comp_Psi_eq_smul_iff` is the lattice half of its relation
`ϖ ∘ Ψ = ζ₃ ϖ ⟺ ϖ(λ₂) = ζ₃ ϖ(λ₁)` on `A₂`. `ζ₃` is `K3Atoms.NaturalSOD.zeta3 = e^{2πi/3}`.

## References

* arXiv:2608.12191 (v3), §`sec:cubic`: Lemma `lem:zero-sector`; v4, Remark
  `rem:coupled-preview` (the paragraph on the `A₂` lattice)
* [BLMS, Prop. and Def. 9.5, (25), Prop. 9.10]
-/

@[expose] public section

namespace K3Atoms.KuzA2Lattice

open Complex

/-! ### The lattice, the Euler form and `Ψ` -/

/-- The Euler form on `A₂ = ℤλ₁ ⊕ ℤλ₂`, Gram matrix `[[−2, 1], [1, −2]]`
(`(a, b) = aλ₁ + bλ₂`).

v3: l. 2875–2877 -/
def chi (v w : ℤ × ℤ) : ℤ := -2 * v.1 * w.1 + v.1 * w.2 + v.2 * w.1 - 2 * v.2 * w.2

/-- `λ₁`. -/
def lam1 : ℤ × ℤ := (1, 0)
/-- `λ₂`. -/
def lam2 : ℤ × ℤ := (0, 1)

theorem chi_gram : chi lam1 lam1 = -2 ∧ chi lam1 lam2 = 1 ∧ chi lam2 lam1 = 1 ∧
    chi lam2 lam2 = -2 := by
  simp [chi, lam1, lam2]

/-- `Ψ(aλ₁ + bλ₂) = aλ₂ + b(−λ₁ − λ₂)`.

v3: l. 2892–2893 -/
def Psi (v : ℤ × ℤ) : ℤ × ℤ := (-v.2, v.1 - v.2)

theorem Psi_lam1 : Psi lam1 = lam2 := by simp [Psi, lam1, lam2]
theorem Psi_lam2 : Psi lam2 = -lam1 - lam2 := by
  simp [Psi, lam1, lam2]

/-- `Ψ` as an additive map. -/
def PsiHom : ℤ × ℤ →+ ℤ × ℤ where
  toFun := Psi
  map_zero' := by simp [Psi]
  map_add' v w := by simp only [Psi, Prod.fst_add, Prod.snd_add, Prod.mk_add_mk]; congr 1 <;> ring

@[simp] theorem PsiHom_apply (v : ℤ × ℤ) : PsiHom v = Psi v := rfl

/-! ### Comparison with the Chern-character model of `K3Atoms.CubicKTheory` -/

/-- `aλ₁ + bλ₂` as a Chern character on the fourfold. -/
def emb (v : ℤ × ℤ) : ℕ → ℚ :=
  fun m ↦ (v.1 : ℚ) * CubicKTheory.lam1 m + (v.2 : ℚ) * CubicKTheory.lam2 m

theorem emb_eq (v : ℤ × ℤ) :
    emb v = CubicKTheory.cls5 (3 * v.1 - 3 * v.2) (-v.1 + 2 * v.2) (-v.1 / 2)
      (v.1 / 6 - v.2 / 3) (v.1 / 8) := by
  funext m
  simp only [emb, CubicKTheory.lam1_eq, CubicKTheory.lam2_eq]
  rcases m with _ | _ | _ | _ | _ | m <;> simp [CubicKTheory.cls5] <;> ring

/-- **`chi` is the HRR Euler form on `A₂`.**

v3: l. 2875–2877 -/
theorem chi4_emb (v w : ℤ × ℤ) : CubicKTheory.chi4 (emb v) (emb w) = chi v w := by
  rw [emb_eq, emb_eq, CubicKTheory.chi4_cls]
  push_cast [chi]
  ring

/-- **`Psi` is `[ΨE] = [E(1)] − χ(O, E(1))[O]` on `A₂`.**

v3: l. 2881–2882; l. 2892–2893 -/
theorem Psi4_emb (v : ℤ × ℤ) : CubicKTheory.Psi4 (emb v) = emb (Psi v) := by
  rw [emb_eq, emb_eq]
  funext m
  rcases m with _ | _ | _ | _ | _ | m <;>
    simp [CubicKTheory.Psi4, CubicKTheory.tw4, CubicKTheory.chi4_cls, KrzSelection.tmul,
      Finset.sum_range_succ, CubicKTheory.chO4, CubicKTheory.cls5, Psi] <;> ring

/-! ### Symmetry and definiteness -/

/-- **`χ` is symmetric.**

v3: beyond (cf. rem:coupled-preview, l. 2315) -/
theorem chi_symm (v w : ℤ × ℤ) : chi v w = chi w v := by
  simp only [chi]; ring

/-- **The skew part of `χ` vanishes:** `χ(v, w) − χ(w, v) = 0`.

v3: beyond (cf. rem:coupled-preview, l. 2315) -/
theorem chi_skew (v w : ℤ × ℤ) : chi v w - chi w v = 0 := by
  rw [chi_symm, sub_self]

theorem chi_self (v : ℤ × ℤ) : chi v v = -2 * (v.1 ^ 2 - v.1 * v.2 + v.2 ^ 2) := by
  simp only [chi]; ring

/-- **`−χ` is positive definite:** `χ(v, v) ≤ −2` for `v ≠ 0`.

v3: beyond (cf. rem:coupled-preview, l. 2315) -/
theorem chi_self_le {v : ℤ × ℤ} (hv : v ≠ 0) : chi v v ≤ -2 := by
  rw [chi_self]
  obtain ⟨a, b⟩ := v
  have key : 0 < a ^ 2 - a * b + b ^ 2 := by
    by_contra h
    push Not at h
    have ha : a ^ 2 = 0 := by nlinarith [sq_nonneg (a - b), sq_nonneg a, sq_nonneg b]
    have hb : b ^ 2 = 0 := by nlinarith [sq_nonneg (a - b), sq_nonneg a, sq_nonneg b]
    exact hv (by simp [pow_eq_zero_iff two_ne_zero |>.mp ha, pow_eq_zero_iff two_ne_zero |>.mp hb])
  simp only
  omega

/-- **No spherical classes in `A₂`:** `χ(v, v) ≠ 2`.

v3: beyond (cf. rem:coupled-preview, l. 2315) -/
theorem chi_self_ne_two (v : ℤ × ℤ) : chi v v ≠ 2 := by
  by_cases hv : v = 0
  · simp [hv, chi]
  · have := chi_self_le hv; omega

/-! ### `Ψ`: an isometry of order three, the Coxeter element -/

/-- **`Ψ` preserves `χ`.**

v3: beyond (cf. rem:coupled-preview, l. 2315) -/
theorem chi_Psi (v w : ℤ × ℤ) : chi (Psi v) (Psi w) = chi v w := by
  simp only [chi, Psi]; ring

/-- **`Ψ³ = id`.**

v3: beyond (cf. rem:coupled-preview, l. 2315) -/
theorem Psi_cube (v : ℤ × ℤ) : Psi (Psi (Psi v)) = v := by
  obtain ⟨a, b⟩ := v
  simp only [Psi, Prod.mk.injEq]; constructor <;> ring

/-- `1 + Ψ + Ψ² = 0`. -/
theorem Psi_sum (v : ℤ × ℤ) : v + Psi v + Psi (Psi v) = 0 := by
  obtain ⟨a, b⟩ := v
  simp only [Psi, Prod.mk_add_mk, Prod.mk_eq_zero]; constructor <;> ring

/-- **`Ψ` fixes no nonzero class.** -/
theorem Psi_fixed {v : ℤ × ℤ} (h : Psi v = v) : v = 0 := by
  obtain ⟨a, b⟩ := v
  simp only [Psi, Prod.mk.injEq] at h
  simp only [Prod.mk_eq_zero]; omega

/-- **`Ψ ≠ id`.**

v3: beyond (cf. rem:coupled-preview, l. 2315) -/
theorem Psi_ne_id : Psi ≠ id := fun h ↦ by
  have := congrFun h lam1
  simp [Psi, lam1] at this

/-- The reflection in `λ₁` for the Cartan form `(·,·) = −χ`: `s₁(v) = v − (v, λ₁)λ₁ =
v + χ(v, λ₁)λ₁`. -/
def refl1 (v : ℤ × ℤ) : ℤ × ℤ := v + chi v lam1 • lam1
/-- The reflection in `λ₂`: `s₂(v) = v + χ(v, λ₂)λ₂`. -/
def refl2 (v : ℤ × ℤ) : ℤ × ℤ := v + chi v lam2 • lam2

theorem refl1_lam1 : refl1 lam1 = -lam1 := by decide
theorem refl2_lam2 : refl2 lam2 = -lam2 := by decide

theorem refl1_refl1 (v : ℤ × ℤ) : refl1 (refl1 v) = v := by
  obtain ⟨a, b⟩ := v
  simp only [refl1, chi, lam1, Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk, Prod.mk.injEq]
  constructor <;> ring

theorem refl2_refl2 (v : ℤ × ℤ) : refl2 (refl2 v) = v := by
  obtain ⟨a, b⟩ := v
  simp only [refl2, chi, lam2, Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk, Prod.mk.injEq]
  constructor <;> ring

theorem chi_refl1 (v w : ℤ × ℤ) : chi (refl1 v) (refl1 w) = chi v w := by
  simp only [refl1, chi, lam1, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul]
  ring

theorem chi_refl2 (v w : ℤ × ℤ) : chi (refl2 v) (refl2 w) = chi v w := by
  simp only [refl2, chi, lam2, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul]
  ring

/-- **`Ψ` is the Coxeter element `s₁ ∘ s₂` of `A₂`.**

v3: beyond (cf. rem:coupled-preview, l. 2315) -/
theorem Psi_eq_refl1_refl2 (v : ℤ × ℤ) : Psi v = refl1 (refl2 v) := by
  obtain ⟨a, b⟩ := v
  simp only [Psi, refl1, refl2, chi, lam1, lam2, Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk,
    Prod.mk.injEq]
  constructor <;> ring

/-- `Ψ² = Ψ⁻¹ = s₂ ∘ s₁`. -/
theorem Psi_sq_eq_refl2_refl1 (v : ℤ × ℤ) : Psi (Psi v) = refl2 (refl1 v) := by
  obtain ⟨a, b⟩ := v
  simp only [Psi, refl1, refl2, chi, lam1, lam2, Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk,
    Prod.mk.injEq]
  constructor <;> ring

/-! ### Charges -/

/-- A charge is determined by its values on `λ₁`, `λ₂`. -/
theorem Z_apply (Z : ℤ × ℤ →+ ℂ) (v : ℤ × ℤ) : Z v = v.1 * Z lam1 + v.2 * Z lam2 := by
  obtain ⟨a, b⟩ := v
  have : ((a, b) : ℤ × ℤ) = a • lam1 + b • lam2 := by simp [lam1, lam2]
  conv_lhs => rw [this]
  rw [map_add, map_zsmul, map_zsmul, zsmul_eq_mul, zsmul_eq_mul]

/-- The charge with `Z(λ₁) = z₁`, `Z(λ₂) = z₂`. -/
def mkZ (z₁ z₂ : ℂ) : ℤ × ℤ →+ ℂ where
  toFun v := v.1 * z₁ + v.2 * z₂
  map_zero' := by simp
  map_add' v w := by simp only [Prod.fst_add, Prod.snd_add, Int.cast_add]; ring

@[simp] theorem mkZ_lam1 (z₁ z₂ : ℂ) : mkZ z₁ z₂ lam1 = z₁ := by simp [mkZ, lam1]
@[simp] theorem mkZ_lam2 (z₁ z₂ : ℂ) : mkZ z₁ z₂ lam2 = z₂ := by simp [mkZ, lam2]

/-- The Möbius map `τ ↦ −(τ + 1)/τ` induced by `Ψ` on `τ = Z(λ₂)/Z(λ₁)`. -/
noncomputable def mob (τ : ℂ) : ℂ := -(τ + 1) / τ

/-- **`Ψ` acts on `τ = Z(λ₂)/Z(λ₁)` by `τ ↦ −(τ + 1)/τ`.**

v3: beyond (cf. rem:coupled-preview, l. 2315) -/
theorem ratio_comp_Psi (Z : ℤ × ℤ →+ ℂ) (h₁ : Z lam1 ≠ 0) (h₂ : Z lam2 ≠ 0) :
    (Z.comp PsiHom) lam2 / (Z.comp PsiHom) lam1 = mob (Z lam2 / Z lam1) := by
  simp only [AddMonoidHom.comp_apply, PsiHom_apply, Psi_lam1, Psi_lam2, map_sub, map_neg, mob]
  field_simp
  ring

/-! ### `ζ₃` and the fixed points of `mob` -/

local notation "ζ₃" => NaturalSOD.zeta3

/-- `ζ₃ = −1/2 + (√3/2) i`. -/
theorem zeta3_eq : ζ₃ = ⟨-1 / 2, Real.sqrt 3 / 2⟩ := by
  have hc : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_three]; norm_num
  have hs : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub,
      Real.sin_pi_div_three]
  apply Complex.ext
  · rw [NaturalSOD.zeta3, Complex.exp_ofReal_mul_I_re, hc]
  · rw [NaturalSOD.zeta3, Complex.exp_ofReal_mul_I_im, hs]

theorem zeta3_im_pos : 0 < (ζ₃).im := by
  rw [zeta3_eq]; simp only; positivity

theorem zeta3_sq_eq : ζ₃ ^ 2 = ⟨-1 / 2, -(Real.sqrt 3 / 2)⟩ := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [zeta3_eq, sq]
  apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im] <;> nlinarith [h3]

theorem zeta3_sq_add_zeta3_add_one : ζ₃ ^ 2 + ζ₃ + 1 = 0 := by
  rw [zeta3_sq_eq, zeta3_eq]
  apply Complex.ext <;> simp

/-- `τ² + τ + 1 = (τ − ζ₃)(τ − ζ₃²)`. -/
theorem sq_add_add_one_factor (τ : ℂ) : τ ^ 2 + τ + 1 = (τ - ζ₃) * (τ - ζ₃ ^ 2) := by
  have h := zeta3_sq_add_zeta3_add_one
  have h3 : ζ₃ ^ 3 = 1 := by linear_combination (ζ₃ - 1) * h
  linear_combination τ * h - h3

/-- **The roots of `τ² + τ + 1` are `ζ₃`, `ζ₃²`.**

v3: beyond (cf. rem:coupled-preview, l. 2315) -/
theorem sq_add_add_one_eq_zero_iff (τ : ℂ) : τ ^ 2 + τ + 1 = 0 ↔ τ = ζ₃ ∨ τ = ζ₃ ^ 2 := by
  rw [sq_add_add_one_factor, mul_eq_zero, sub_eq_zero, sub_eq_zero]

/-- **The fixed points of `τ ↦ −(τ + 1)/τ` are the roots of `τ² + τ + 1`.**

v3: beyond (cf. rem:coupled-preview, l. 2315) -/
theorem mob_fixed_iff {τ : ℂ} (hτ : τ ≠ 0) : mob τ = τ ↔ τ ^ 2 + τ + 1 = 0 := by
  rw [mob, div_eq_iff hτ]
  constructor <;> intro h <;> linear_combination -h

/-- **`ζ₃` is the fixed point of `mob` in the upper half plane.**

v3: beyond (cf. rem:coupled-preview, l. 2315) -/
theorem mob_fixed_im_pos_iff {τ : ℂ} (hτ : τ ≠ 0) : (mob τ = τ ∧ 0 < τ.im) ↔ τ = ζ₃ := by
  rw [mob_fixed_iff hτ, sq_add_add_one_eq_zero_iff]
  constructor
  · rintro ⟨rfl | rfl, him⟩
    · rfl
    · rw [zeta3_sq_eq] at him
      have : 0 < Real.sqrt 3 / 2 := by positivity
      simp only at him; linarith
  · rintro rfl; exact ⟨Or.inl rfl, zeta3_im_pos⟩

/-- **`Ψ`-equivariant charges:** `Z ∘ Ψ = ζ₃ Z` iff `Z(λ₂) = ζ₃ Z(λ₁)` (the relation
`ϖ ∘ Ψ = ζ₃ ϖ`, `ϖ(λ₂) = ζ₃ ϖ(λ₁)` of Lemma `lem:zero-sector`(2), on `A₂`).

v3: lem:zero-sector, l. 2765; l. 2891–2894 -/
theorem comp_Psi_eq_smul_iff (Z : ℤ × ℤ →+ ℂ) :
    Z.comp PsiHom = ζ₃ • Z ↔ Z lam2 = ζ₃ * Z lam1 := by
  constructor
  · intro h
    have := DFunLike.congr_fun h lam1
    simpa [Psi_lam1] using this
  · intro h
    ext v
    · simp only [AddMonoidHom.comp_apply, PsiHom_apply, AddMonoidHom.smul_apply, smul_eq_mul]
      rw [Z_apply, Z_apply Z v, h]
      simp only [Psi]
      push_cast
      linear_combination (-(v.2 : ℂ) * Z lam1) * zeta3_sq_add_zeta3_add_one

/-! ### Orientation and the absence of walls -/

/-- `Im(conj Z(λ₁) · ζ₃ Z(λ₁)) = (√3/2)|Z(λ₁)|²`.

v3: l. 2898–2899 -/
theorem im_conj_mul_zeta3 (z : ℂ) :
    ((starRingEnd ℂ) z * (ζ₃ * z)).im = Real.sqrt 3 / 2 * Complex.normSq z := by
  rw [zeta3_eq]
  simp [Complex.mul_im, Complex.mul_re, Complex.normSq_apply]
  ring

/-- **The orientation of an equivariant charge:** if `Z(λ₂) = ζ₃ Z(λ₁) ≠ 0`, then
`Im(conj Z(λ₁) · Z(λ₂)) > 0`.

v3: l. 2898–2899 -/
theorem orient_of_zeta3 (Z : ℤ × ℤ →+ ℂ) (h : Z lam2 = ζ₃ * Z lam1) (h₁ : Z lam1 ≠ 0) :
    0 < ((starRingEnd ℂ) (Z lam1) * Z lam2).im := by
  rw [h, im_conj_mul_zeta3]
  exact mul_pos (by positivity) (Complex.normSq_pos.mpr h₁)

/-- `ℝ`-independence from the orientation: if `Im(conj z₁ · z₂) ≠ 0` and `x z₁ + y z₂ = 0` with
`x, y` real, then `x = y = 0`. -/
theorem real_indep {z₁ z₂ : ℂ} (hz : ((starRingEnd ℂ) z₁ * z₂).im ≠ 0) {x y : ℝ}
    (h : (x : ℂ) * z₁ + y * z₂ = 0) : x = 0 ∧ y = 0 := by
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, add_zero, Complex.zero_re, Complex.zero_im] at hre him
  simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im] at hz
  have hD : z₁.re * z₂.im - z₁.im * z₂.re ≠ 0 := by intro h0; apply hz; linarith
  constructor
  · have : x * (z₁.re * z₂.im - z₁.im * z₂.re) = 0 := by
      linear_combination z₂.im * hre - z₂.re * him
    exact (mul_eq_zero.mp this).resolve_right hD
  · have : y * (z₁.re * z₂.im - z₁.im * z₂.re) = 0 := by
      linear_combination z₁.re * him - z₁.im * hre
    exact (mul_eq_zero.mp this).resolve_right hD

/-- **No walls in `A₂`:** if `Z(λ₁)`, `Z(λ₂)` are `ℝ`-independent (`Im(conj Z(λ₁) Z(λ₂)) ≠ 0`),
`v ≠ 0` and `Z(w) = r Z(v)` with `r > 0`, then `m w = n v` for positive integers `m`, `n`
(explicitly `m = a² + b²`, `n = ac + bd` for `v = (a, b)`, `w = (c, d)`).

v3: beyond (cf. rem:coupled-preview, l. 2315) -/
theorem no_walls (Z : ℤ × ℤ →+ ℂ) (hZ : ((starRingEnd ℂ) (Z lam1) * Z lam2).im ≠ 0)
    {v w : ℤ × ℤ} (hv : v ≠ 0) {r : ℝ} (hr : 0 < r) (h : Z w = (r : ℂ) * Z v) :
    ∃ m n : ℤ, 0 < m ∧ 0 < n ∧ m • w = n • v := by
  obtain ⟨a, b⟩ := v
  obtain ⟨c, d⟩ := w
  rw [Z_apply, Z_apply Z (a, b)] at h
  have h' : (((c : ℝ) - r * a : ℝ) : ℂ) * Z lam1 + (((d : ℝ) - r * b : ℝ) : ℂ) * Z lam2 = 0 := by
    push_cast; simp only at h; linear_combination h
  obtain ⟨h1, h2⟩ := real_indep hZ h'
  have hc : (c : ℝ) = r * a := by linarith
  have hd : (d : ℝ) = r * b := by linarith
  have hab : 0 < a ^ 2 + b ^ 2 := by
    rcases (show a ≠ 0 ∨ b ≠ 0 by
      by_contra h0; push Not at h0; exact hv (by simp [h0.1, h0.2])) with ha | hb
    · have := pow_pos (abs_pos.mpr ha) 2; rw [sq_abs] at this; nlinarith [sq_nonneg b]
    · have := pow_pos (abs_pos.mpr hb) 2; rw [sq_abs] at this; nlinarith [sq_nonneg a]
  have hcross : a * d = b * c := by
    have : ((a * d : ℤ) : ℝ) = ((b * c : ℤ) : ℝ) := by push_cast; rw [hc, hd]; ring
    exact_mod_cast this
  have hn : 0 < a * c + b * d := by
    have : ((a * c + b * d : ℤ) : ℝ) = r * ((a ^ 2 + b ^ 2 : ℤ) : ℝ) := by
      push_cast; rw [hc, hd]; ring
    have hpos : (0 : ℝ) < r * ((a ^ 2 + b ^ 2 : ℤ) : ℝ) :=
      mul_pos hr (by exact_mod_cast hab)
    rw [← this] at hpos; exact_mod_cast hpos
  refine ⟨a ^ 2 + b ^ 2, a * c + b * d, hab, hn, ?_⟩
  simp only [Prod.smul_mk, smul_eq_mul, Prod.mk.injEq]
  constructor
  · linear_combination (-b) * hcross
  · linear_combination a * hcross

/-- **No walls for an equivariant charge:** the hypothesis of `no_walls` holds when
`Z(λ₂) = ζ₃ Z(λ₁)` and `Z(λ₁) ≠ 0` (in particular for `ϖ` on `A₂`).

v3: beyond (cf. rem:coupled-preview, l. 2315) -/
theorem no_walls_of_zeta3 (Z : ℤ × ℤ →+ ℂ) (hζ : Z lam2 = ζ₃ * Z lam1) (h₁ : Z lam1 ≠ 0)
    {v w : ℤ × ℤ} (hv : v ≠ 0) {r : ℝ} (hr : 0 < r) (h : Z w = (r : ℂ) * Z v) :
    ∃ m n : ℤ, 0 < m ∧ 0 < n ∧ m • w = n • v :=
  no_walls Z (orient_of_zeta3 Z hζ h₁).ne' hv hr h

/-- **No walls for the BLMS charges** `Z_α(λ₁) = 3 − i(2α² + 7/8)`, `Z_α(λ₂) = i(4α² + 7/4)`
(orientation `CubicKTheory.orient_A2`).

v3: beyond (cf. rem:coupled-preview, l. 2315; l. 2898–2904) -/
theorem no_walls_blms (α : ℝ) {v w : ℤ × ℤ} (hv : v ≠ 0) {r : ℝ} (hr : 0 < r)
    (h : mkZ ⟨3, -(2 * α ^ 2 + 7 / 8)⟩ ⟨0, 4 * α ^ 2 + 7 / 4⟩ w =
      (r : ℂ) * mkZ ⟨3, -(2 * α ^ 2 + 7 / 8)⟩ ⟨0, 4 * α ^ 2 + 7 / 4⟩ v) :
    ∃ m n : ℤ, 0 < m ∧ 0 < n ∧ m • w = n • v := by
  refine no_walls _ ?_ hv hr h
  rw [mkZ_lam1, mkZ_lam2, (CubicKTheory.orient_A2 α).1]
  exact (CubicKTheory.orient_A2 α).2.ne'

end K3Atoms.KuzA2Lattice
