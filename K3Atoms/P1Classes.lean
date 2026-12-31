module

public import Mathlib

/-!
# K-theory classes on ℙ¹ and ℙ¹ × ℙ¹; binding objects on ℙ¹

Supports, in arXiv:2608.12191, the class bookkeeping on ℙ¹ and ℙ¹ × ℙ¹.

## Main definitions

* `chO`, `chPt`: the classes of `𝒪(n)` and of a point on ℙ¹;
* `chO2`: the Chern character of `𝒪(p,q)` on ℙ¹ × ℙ¹.

## Main results

* `P1_lineBundle_binding_iff`: the definition of *binding object* after Def. `def:sectorial`
  (v3: l. 1205–1211) is a stable object whose class is not supported on a single factor of
  `K₀(𝒟₁) ⊕ ⋯ ⊕ K₀(𝒟_ℓ)`; Prop. `prop:P1-entry`(1) (v3: prop:P1-entry, l. 1619), and the
  corresponding statements of the remark on the flow (v3: rem:flow, l. 1706), and of the
  introduction (v3: l. 164–172): in the geometric chamber every line bundle is stable (Okada), and
  `𝒪(n)` is a binding object for `⟨𝒪, 𝒪(1)⟩` exactly when `n ∉ {0, 1}`, so the binding objects
  are **not** only the torsion sheaves;
* `P1xP1_point_class`, `P1xP1_delta_class`: the class bookkeeping on ℙ¹ × ℙ¹ used in §5 (point
  class; `δ = h₁ − h₂`, the class exchanged by the swap of Lemma `lem:swap`)
  (v3: lem:swap, l. 1917).

## Implementation notes

Coordinates: `K₀(ℙ¹) ≅ ℤ²` by `(rank, degree)`; on ℙ¹ × ℙ¹ the Chern character
`(rk, c₁·h₂, c₁·h₁, ch₂)`, with `ch 𝒪(p,q) = (1, p, q, p q)`.

## References

* arXiv:2608.12191 (v3), Def. `def:sectorial`, Prop. `prop:P1-entry`, Remark `rem:flow`,
  Lemma `lem:swap`, §5;
* Okada, for the stability of line bundles in the geometric chamber.
-/

@[expose] public section

namespace K3Atoms.P1Classes

/-! ### ℙ¹ -/

/-- Chern character coordinates `(rank, degree)` of `𝒪(n)` on `K₀(ℙ¹) ≅ ℤ²`.

v3: l. 1654–1661 -/
def chO (n : ℤ) : ℤ × ℤ := (1, n)

/-- Class of a skyscraper sheaf `𝒪_p`. -/
def chPt : ℤ × ℤ := (0, 1)

/-- `[𝒪(n)] = (1 − n)[𝒪] + n[𝒪(1)]`.

v3: l. 1654–1659 -/
theorem P1_lineBundle_class (n : ℤ) : chO n = (1 - n) • chO 0 + n • chO 1 := by
  simp [chO]

/-- `[𝒪_p] = [𝒪(1)] − [𝒪]`.

v3: l. 1654–1659 -/
theorem P1_skyscraper_class : chPt = chO 1 - chO 0 := by
  simp [chPt, chO]

/-- The coordinates of a class in the exceptional basis `([𝒪], [𝒪(1)])` are unique. -/
theorem P1_basis_coords_unique (u v u' v' : ℤ)
    (h : u • chO 0 + v • chO 1 = u' • chO 0 + v' • chO 1) : u = u' ∧ v = v' := by
  simp only [chO, Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul] at h
  omega

/-- `𝒪(n)` has nonzero components on both `[𝒪]` and `[𝒪(1)]` iff `n ∉ {0, 1}`: in the
geometric chamber, where every line bundle is stable, these line bundles are binding
objects for `⟨𝒪, 𝒪(1)⟩`.

v3: l. 1654–1661; prop:P1-entry, l. 1619 -/
theorem P1_lineBundle_binding_iff (n : ℤ) : (1 - n ≠ 0 ∧ n ≠ 0) ↔ (n ≠ 0 ∧ n ≠ 1) := by
  omega

/-- Binding criterion stated on classes: the class of `𝒪(n)` is supported on a single factor
(`ℤ[𝒪]` or `ℤ[𝒪(1)]`) iff `n = 0` or `n = 1`.

v3: l. 1654–1661; l. 1205–1211 -/
theorem P1_lineBundle_single_factor_iff (n : ℤ) :
    ((∃ u : ℤ, chO n = u • chO 0) ∨ (∃ v : ℤ, chO n = v • chO 1)) ↔ (n = 0 ∨ n = 1) := by
  constructor
  · rintro (⟨u, hu⟩ | ⟨v, hv⟩)
    · simp only [chO, Prod.ext_iff, Prod.smul_mk, smul_eq_mul] at hu; omega
    · simp only [chO, Prod.ext_iff, Prod.smul_mk, smul_eq_mul] at hv; omega
  · rintro (rfl | rfl)
    · exact Or.inl ⟨1, by simp [chO]⟩
    · exact Or.inr ⟨1, by simp [chO]⟩

/-! ### ℙ¹ × ℙ¹ -/

/-- `ch(𝒪(p,q)) = (1, p, q, p q)` in the coordinates `(rk, c₁·h₂, c₁·h₁, ch₂)`. -/
def chO2 (p q : ℤ) : ℤ × ℤ × ℤ × ℤ := (1, p, q, p * q)

/-- `[𝒪_pt] = [𝒪] − [𝒪(1,0)] − [𝒪(0,1)] + [𝒪(1,1)]`.

v3: rem:koszul, l. 2133 -/
theorem P1xP1_point_class :
    chO2 0 0 - chO2 1 0 - chO2 0 1 + chO2 1 1 = ((0 : ℤ), (0 : ℤ), (0 : ℤ), (1 : ℤ)) := by
  simp [chO2]

/-- `δ = [𝒪(1,0)] − [𝒪(0,1)] = h₁ − h₂`.

v3: lem:swap, l. 1917 -/
theorem P1xP1_delta_class : chO2 1 0 - chO2 0 1 = ((0 : ℤ), (1 : ℤ), (-1 : ℤ), (0 : ℤ)) := by
  simp [chO2]

end K3Atoms.P1Classes
