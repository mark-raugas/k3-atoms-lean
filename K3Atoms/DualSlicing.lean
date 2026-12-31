module

public import Mathlib

/-!
# The dual stability condition `σ^∨` (Prop. `prop:dual-geometric`)

Supports the first step of the proof of Prop. `prop:dual-geometric` of arXiv:2608.12191
(v3: l. 3672–3677): for `σ = (Z, 𝒫)` and the derived dual `E^∨ = RHom(E, O)`,
the pair `σ^∨` with slicing `𝒫^∨(φ) = 𝒫(−φ)^∨` and central charge `Z^∨(E) = conj Z(E^∨)` is a
stability condition; it is geometric when `σ` is, because `O_x^∨ = O_x[−dim X]`; and the further
facts the proof uses: `𝒫^∨(−1−ε, −ε] = 𝒫[ε, 1+ε)^∨` (v3: l. 3692–3695) and the gluing condition is
self-dual (v3: l. 3695–3696).

## Main definitions

Mathlib has no triangulated categories or stability conditions, so the statement is proved in
an abstract model:

* `Slicing`: objects, shifts, Hom-vanishing, filtrations by exact triangles (`Tower E L`: a
  filtration `0 = E_0 → E_1 → ⋯ → E_k = E` with cones `L`, bottom first), the slicing `P`, a
  choice of Harder–Narasimhan filtration `hn`, and the central charge `Z`, with Bridgeland's
  axioms: (a) `P(φ + k) = P(φ)[k]`, (b) `Hom(P(φ₁), P(φ₂)) = 0` for `φ₁ > φ₂`, (c) HN
  filtrations with nonzero factors of strictly decreasing phase, and compatibility
  `Z(P(φ) ∖ 0) ⊂ ℝ_{>0} e^{iπφ}`, `Z` additive on filtrations;
* `Duality`: a contravariant involution `D` (the derived dual): `D² = id`, `D(E[k]) = (DE)[−k]`,
  `Hom(DA, DB) ≅ Hom(B, A)`, and `D` reverses filtrations (it sends exact triangles to exact
  triangles with the arrows reversed).

* `Duality.dual`: the dual slicing and central charge `σ^∨`.

## Main results

* `dual`: **`σ^∨` is a slicing with compatible central charge**, with `P^∨(φ) E :↔ P(−φ)(DE)`,
  the HN filtration of `E` the dual of that of `DE`, reversed, and `Z^∨ = conj ∘ Z ∘ D`;
  `mem_dual_iff`: `P^∨(φ)` is the image `𝒫(−φ)^∨` of `P(−φ)` under `D`, as in the paper;
* `dual_dual_P`, `dual_dual_Z`: `σ^∨∨ = σ`;
* `dual_PI`, `dual_heart`: `𝒫^∨(I) = 𝒫(−I)^∨` for every set of phases, in particular
  `𝒫^∨(−1−ε, −ε] = 𝒫[ε, 1+ε)^∨`;
* `homLeZero_dual`: `Hom^{≤0}(A, B) = 0 ↔ Hom^{≤0}(DB, DA) = 0` (the gluing condition is
  self-dual, with the order of the factors reversed);
* `dual_stable_iff`, `stable_shift`, `dual_geometric`: `E` is `σ^∨`-stable of phase `φ` iff `DE`
  is `σ`-stable of phase `−φ`; if every point object satisfies `D O_x = O_x[−d]` and is
  `σ`-stable of phase `φ₀`, every point object is `σ^∨`-stable of phase `d − φ₀`;
* consistency: `toySlicing` (`D^b(pt)` on its indecomposables, `D = RHom(−, ℂ)`) with
  `toyDuality` satisfies every field, and `toy_dual_geometric` applies.

## Implementation notes

**Not formalized:** the support property of `σ^∨` (it follows from that of `σ` because `D` acts
isometrically on the numerical lattice; it is not part of the model), and that the derived dual
of a smooth projective variety has the listed properties.

## References

* arXiv:2608.12191 (v3), Prop. `prop:dual-geometric`.
-/

@[expose] public section

namespace K3Atoms.DualSlicing

open Complex ComplexConjugate
open scoped Pointwise

universe u

/-- A slicing with a compatible central charge (a pre-stability condition without the support
property).

v3: l. 3672–3677 -/
structure Slicing where
  /-- The objects of the model. -/
  Obj : Type u
  /-- The zero object. -/
  zero : Obj
  /-- The shift `E ↦ E[k]`. -/
  shift : ℤ → Obj → Obj
  /-- `HomZero A B`: `Hom(A, B) = 0`. -/
  HomZero : Obj → Obj → Prop
  /-- `Tower E L`: a filtration of `E` by exact triangles with cones `L`, bottom first. -/
  Tower : Obj → List Obj → Prop
  /-- `P φ E`: `E ∈ 𝒫(φ)`. -/
  P : ℝ → Obj → Prop
  /-- The Harder–Narasimhan factors of `E` with their phases, bottom first. -/
  hn : Obj → List (ℝ × Obj)
  /-- The central charge. -/
  Z : Obj → ℂ
  shift_zero : ∀ E, shift 0 E = E
  shift_add : ∀ (m k : ℤ) E, shift m (shift k E) = shift (m + k) E
  shift_zero_obj : ∀ k : ℤ, shift k zero = zero
  shift_hom : ∀ (k : ℤ) A B, HomZero (shift k A) (shift k B) ↔ HomZero A B
  tower_shift : ∀ (k : ℤ) E L, Tower E L → Tower (shift k E) (L.map (shift k))
  zero_mem : ∀ φ, P φ zero
  /-- (a) `𝒫(φ + k) = 𝒫(φ)[k]`. -/
  P_shift : ∀ (φ : ℝ) (k : ℤ) E, P φ E ↔ P (φ + k) (shift k E)
  /-- (b) `Hom(𝒫(φ₁), 𝒫(φ₂)) = 0` for `φ₁ > φ₂`. -/
  hom_vanish : ∀ (φ₁ φ₂ : ℝ) A B, φ₂ < φ₁ → P φ₁ A → P φ₂ B → HomZero A B
  /-- (c) the HN filtration. -/
  hn_tower : ∀ E, Tower E ((hn E).map Prod.snd)
  /-- (c) its factors are nonzero and lie in the slices of their phases. -/
  hn_mem : ∀ E, ∀ x ∈ hn E, P x.1 x.2 ∧ x.2 ≠ zero
  /-- (c) the phases strictly decrease (bottom first). -/
  hn_dec : ∀ E, (hn E).Pairwise fun x y ↦ y.1 < x.1
  /-- `Z` is additive (it factors through `K₀`). -/
  Z_add : ∀ E L, Tower E L → Z E = (L.map Z).sum
  /-- Compatibility: `Z(E) ∈ ℝ_{>0} e^{iπφ}` for `0 ≠ E ∈ 𝒫(φ)`. -/
  Z_mem : ∀ (φ : ℝ) E, P φ E → E ≠ zero → ∃ m : ℝ, 0 < m ∧ Z E = m * exp (Real.pi * φ * I)

/-- A contravariant involution (the derived dual `E ↦ E^∨`).

v3: l. 3672–3677 -/
structure Duality (S : Slicing.{u}) where
  /-- The duality `E ↦ E^∨` on objects. -/
  D : S.Obj → S.Obj
  D_D : ∀ E, D (D E) = E
  D_zero : D S.zero = S.zero
  /-- `(E[k])^∨ = E^∨[−k]`. -/
  D_shift : ∀ (k : ℤ) E, D (S.shift k E) = S.shift (-k) (D E)
  /-- `Hom(A^∨, B^∨) ≅ Hom(B, A)`. -/
  D_hom : ∀ A B, S.HomZero (D A) (D B) ↔ S.HomZero B A
  /-- `D` reverses filtrations. -/
  D_tower : ∀ E L, S.Tower E L → S.Tower (D E) (L.reverse.map D)

namespace Duality

variable {S : Slicing.{u}} (δ : Duality S)

theorem D_injective : Function.Injective δ.D := fun A B h ↦ by
  rw [← δ.D_D A, h, δ.D_D]

theorem D_ne_zero {E : S.Obj} (h : E ≠ S.zero) : δ.D E ≠ S.zero := fun h0 ↦
  h (by rw [← δ.D_D E, h0, δ.D_zero])

end Duality

namespace Slicing

variable (S : Slicing.{u}) (δ : Duality S)

/-- **The dual slicing `σ^∨`**: `𝒫^∨(φ) = 𝒫(−φ)^∨`, `Z^∨(E) = conj Z(E^∨)`.

v3: l. 3673–3675 -/
noncomputable def dual : Slicing.{u} where
  Obj := S.Obj
  zero := S.zero
  shift := S.shift
  HomZero := S.HomZero
  Tower := S.Tower
  P φ E := S.P (-φ) (δ.D E)
  hn E := ((S.hn (δ.D E)).map fun x ↦ (-x.1, δ.D x.2)).reverse
  Z E := conj (S.Z (δ.D E))
  shift_zero := S.shift_zero
  shift_add := S.shift_add
  shift_zero_obj := S.shift_zero_obj
  shift_hom := S.shift_hom
  tower_shift := S.tower_shift
  zero_mem φ := by simp only [δ.D_zero]; exact S.zero_mem _
  P_shift φ k E := by
    simp only [δ.D_shift]
    rw [S.P_shift (-φ) (-k) (δ.D E)]
    push_cast
    rw [show -φ + -(k : ℝ) = -(φ + k) by ring]
  hom_vanish φ₁ φ₂ A B h hA hB := by
    have := S.hom_vanish (-φ₂) (-φ₁) (δ.D B) (δ.D A) (by linarith) hB hA
    exact (δ.D_hom B A).mp this
  hn_tower E := by
    have := δ.D_tower _ _ (S.hn_tower (δ.D E))
    rw [δ.D_D] at this
    simpa [List.map_reverse, List.map_map, Function.comp_def] using this
  hn_mem E x hx := by
    rw [List.mem_reverse, List.mem_map] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    obtain ⟨hP, h0⟩ := S.hn_mem _ y hy
    refine ⟨?_, δ.D_ne_zero h0⟩
    simp only [neg_neg, δ.D_D]; exact hP
  hn_dec E := by
    rw [List.pairwise_reverse, List.pairwise_map]
    refine (S.hn_dec (δ.D E)).imp fun h ↦ ?_
    simp only; linarith
  Z_add E L h := by
    have := S.Z_add _ _ (δ.D_tower E L h)
    rw [this, map_list_sum]
    simp only [List.map_reverse, List.sum_reverse, List.map_map]
    rfl
  Z_mem φ E hP h0 := by
    obtain ⟨m, hm, hZ⟩ := S.Z_mem _ _ hP (δ.D_ne_zero h0)
    refine ⟨m, hm, ?_⟩
    rw [hZ, map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
    congr 2
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
    push_cast; ring

variable {S}

/-- `𝒫^∨(φ)` is the image of `𝒫(−φ)` under the dual, as in the paper: `𝒫^∨(φ) = 𝒫(−φ)^∨`.

v3: l. 3673–3674 -/
theorem mem_dual_iff (φ : ℝ) (E : S.Obj) :
    (S.dual δ).P φ E ↔ ∃ B, S.P (-φ) B ∧ E = δ.D B := by
  constructor
  · intro h; exact ⟨δ.D E, h, (δ.D_D E).symm⟩
  · rintro ⟨B, hB, rfl⟩
    change S.P (-φ) (δ.D (δ.D B))
    rw [δ.D_D]; exact hB

/-- The dual of the dual has the original slices.

v3: beyond (cf. l. 3673–3675) -/
theorem dual_dual_P (φ : ℝ) (E : S.Obj) : S.P (-(-φ)) (δ.D (δ.D E)) ↔ S.P φ E := by
  rw [neg_neg, δ.D_D]

/-- The dual of the dual has the original central charge.

v3: beyond (cf. l. 3673–3675) -/
theorem dual_dual_Z (E : S.Obj) : conj (conj (S.Z (δ.D (δ.D E)))) = S.Z E := by
  rw [Complex.conj_conj, δ.D_D]

/-- `𝒫(I)`: all HN phases of `E` lie in `I`. -/
def PI (S : Slicing.{u}) (I : Set ℝ) (E : S.Obj) : Prop := ∀ x ∈ S.hn E, x.1 ∈ I

/-- **`𝒫^∨(I) = 𝒫(−I)^∨`**.

v3: beyond (cf. l. 3692–3693) -/
theorem dual_PI (I : Set ℝ) (E : S.Obj) : (S.dual δ).PI I E ↔ S.PI (-I) (δ.D E) := by
  change (∀ x ∈ ((S.hn (δ.D E)).map fun x ↦ (-x.1, δ.D x.2)).reverse, x.1 ∈ I) ↔ _
  simp only [List.mem_reverse, List.mem_map, forall_exists_index, and_imp]
  constructor
  · intro h x hx
    change -x.1 ∈ I
    exact h _ x hx rfl
  · rintro h _ x hx rfl
    exact h x hx

/-- **`𝒫^∨(−1−ε, −ε] = 𝒫[ε, 1+ε)^∨`**.

v3: l. 3692–3695 -/
theorem dual_heart (ε : ℝ) (E : S.Obj) :
    (S.dual δ).PI (Set.Ioc (-1 - ε) (-ε)) E ↔ S.PI (Set.Ico ε (1 + ε)) (δ.D E) := by
  rw [dual_PI, Set.neg_Ioc, neg_neg, neg_sub, sub_neg_eq_add, add_comm ε 1]

/-- `Hom^{≤0}(A, B) = 0`. -/
def HomLeZero (S : Slicing.{u}) (A B : S.Obj) : Prop := ∀ k : ℤ, k ≤ 0 → S.HomZero A (S.shift k B)

/-- **The gluing condition is self-dual**: `Hom^{≤0}(A, B) = 0 ↔ Hom^{≤0}(B^∨, A^∨) = 0`.

v3: l. 3695–3696 -/
theorem homLeZero_dual (A B : S.Obj) : S.HomLeZero A B ↔ S.HomLeZero (δ.D B) (δ.D A) := by
  have key : ∀ k : ℤ, S.HomZero (δ.D B) (S.shift k (δ.D A)) ↔ S.HomZero A (S.shift k B) := by
    intro k
    have h1 : S.shift k (δ.D A) = δ.D (S.shift (-k) A) := by rw [δ.D_shift, neg_neg]
    rw [h1, δ.D_hom, ← S.shift_hom k, S.shift_add, add_neg_cancel, S.shift_zero]
  exact forall_congr' fun k ↦ imp_congr_right fun _ ↦ (key k).symm

/-- `σ`-stability of phase `φ`: `E ∈ 𝒫(φ)` is a simple object of the abelian category `𝒫(φ)`. -/
def Stable (S : Slicing.{u}) (φ : ℝ) (E : S.Obj) : Prop :=
  S.P φ E ∧ E ≠ S.zero ∧
    ∀ A B, S.P φ A → S.P φ B → S.Tower E [A, B] → A = S.zero ∨ B = S.zero

/-- **`σ^∨`-stability is `σ`-stability of the dual**: `E` is `σ^∨`-stable of phase `φ` iff `E^∨`
is `σ`-stable of phase `−φ`.

v3: l. 3675–3677 -/
theorem dual_stable_iff (φ : ℝ) (E : S.Obj) :
    (S.dual δ).Stable φ E ↔ S.Stable (-φ) (δ.D E) := by
  constructor
  · rintro ⟨hP, h0, hs⟩
    refine ⟨hP, δ.D_ne_zero h0, fun A B hA hB ht ↦ ?_⟩
    have ht' := δ.D_tower _ _ ht
    simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
      List.map_cons, List.map_nil, δ.D_D] at ht'
    have hA' : (S.dual δ).P φ (δ.D A) := by
      change S.P (-φ) (δ.D (δ.D A)); rw [δ.D_D]; exact hA
    have hB' : (S.dual δ).P φ (δ.D B) := by
      change S.P (-φ) (δ.D (δ.D B)); rw [δ.D_D]; exact hB
    rcases hs _ _ hB' hA' ht' with h | h
    · right; have h' : δ.D B = S.zero := h; rw [← δ.D_D B, h', δ.D_zero]
    · left; have h' : δ.D A = S.zero := h; rw [← δ.D_D A, h', δ.D_zero]
  · rintro ⟨hP, h0, hs⟩
    refine ⟨hP, fun h ↦ h0 (by rw [h]; exact δ.D_zero), fun A B hA hB ht ↦ ?_⟩
    have ht' : S.Tower (δ.D E) [δ.D B, δ.D A] := δ.D_tower E [A, B] ht
    rcases hs _ _ hB hA ht' with h | h
    · right; rw [← δ.D_D B, h, δ.D_zero]; rfl
    · left; rw [← δ.D_D A, h, δ.D_zero]; rfl

/-- Stability is preserved by shifts: `E` stable of phase `φ` ⇒ `E[k]` stable of phase `φ + k`. -/
theorem stable_shift {φ : ℝ} {E : S.Obj} (h : S.Stable φ E) (k : ℤ) :
    S.Stable (φ + k) (S.shift k E) := by
  obtain ⟨hP, h0, hs⟩ := h
  have back : ∀ (m : ℤ) X, S.shift (-m) (S.shift m X) = X := fun m X ↦ by
    rw [S.shift_add, neg_add_cancel, S.shift_zero]
  have back' : ∀ (m : ℤ) X, S.shift m (S.shift (-m) X) = X := fun m X ↦ by
    rw [S.shift_add, add_neg_cancel, S.shift_zero]
  refine ⟨(S.P_shift φ k E).mp hP, fun h ↦ h0 (by rw [← back k E, h, S.shift_zero_obj]), ?_⟩
  intro A B hA hB ht
  have ht' := S.tower_shift (-k) _ _ ht
  simp only [List.map_cons, List.map_nil, back] at ht'
  have hA' : S.P φ (S.shift (-k) A) := by
    rw [S.P_shift φ k, back']; exact hA
  have hB' : S.P φ (S.shift (-k) B) := by
    rw [S.P_shift φ k, back']; exact hB
  rcases hs _ _ hA' hB' ht' with h | h
  · left; rw [← back' k A, h, S.shift_zero_obj]
  · right; rw [← back' k B, h, S.shift_zero_obj]

/-- **`σ^∨` is geometric when `σ` is**: if every point object `O_x` satisfies
`O_x^∨ = O_x[−d]` and is `σ`-stable of phase `φ₀`, then every `O_x` is `σ^∨`-stable of the common
phase `d − φ₀`.

v3: l. 3675–3677 -/
theorem dual_geometric {X : Type*} (pt : X → S.Obj) (d : ℤ) (φ₀ : ℝ)
    (hD : ∀ x, δ.D (pt x) = S.shift (-d) (pt x)) (hst : ∀ x, S.Stable φ₀ (pt x)) (x : X) :
    (S.dual δ).Stable (d - φ₀) (pt x) := by
  rw [dual_stable_iff, hD]
  have := stable_shift (hst x) (-d)
  rwa [show φ₀ + ((-d : ℤ) : ℝ) = -(d - φ₀) by push_cast; ring] at this

end Slicing

/-! ### Consistency: `D^b(pt)` -/

/-- The central charge of `D^b(pt)`: `Z(ℂ[k]) = (−1)^k`. -/
noncomputable def toyZ : Option ℤ → ℂ
  | none => 0
  | some k => (-1 : ℂ) ^ k

theorem toyZ_sum : ∀ L : List (Option ℤ),
    (L.map toyZ).sum = ((L.filterMap id).map fun k ↦ toyZ (some k)).sum
  | [] => rfl
  | none :: L => by simp [toyZ, toyZ_sum L]
  | some k :: L => by simp [toyZ_sum L]

/-- `D^b(pt)` on its indecomposable objects: `none` is `0`, `some k` is `ℂ[k]`, of phase `k`; a
filtration of `E` has exactly one nonzero cone, `E` itself.

v3: beyond (cf. prop:dual-geometric, l. 3651) -/
noncomputable abbrev toySlicing : Slicing.{0} where
  Obj := Option ℤ
  zero := none
  shift k := Option.map (· + k)
  HomZero X Y := X = none ∨ X ≠ Y
  Tower E L := L.filterMap id = E.toList
  P φ E := E = none ∨ ∃ k : ℤ, E = some k ∧ φ = k
  hn E := E.toList.map fun k : ℤ ↦ ((k : ℝ), some k)
  Z := toyZ
  shift_zero E := by cases E <;> simp
  shift_add m k E := by cases E <;> simp [add_assoc, add_comm k m]
  shift_zero_obj _ := rfl
  shift_hom k A B := by cases A <;> cases B <;> simp
  tower_shift k E L h := by
    show (L.map (Option.map (· + k))).filterMap id = (Option.map (· + k) E).toList
    rw [List.filterMap_map, Option.toList_map, ← h, List.map_filterMap]
    rfl
  zero_mem _ := Or.inl rfl
  P_shift φ k E := by
    cases E with
    | none => simp
    | some j =>
      simp only [Option.map_some, reduceCtorEq, false_or, Option.some.injEq, exists_eq_left']
      push_cast
      constructor <;> intro h <;> linarith
  hom_vanish φ₁ φ₂ A B h hA hB := by
    rcases hA with rfl | ⟨a, rfl, rfl⟩
    · exact Or.inl rfl
    · right
      rcases hB with rfl | ⟨b, rfl, rfl⟩
      · simp
      · intro hab
        have : a = b := Option.some.inj hab
        subst this; exact lt_irrefl _ h
  hn_tower E := by cases E <;> rfl
  hn_mem E x hx := by
    cases E with
    | none => simp at hx
    | some k =>
      simp only [Option.toList_some, List.map_cons, List.map_nil, List.mem_singleton] at hx
      subst hx
      exact ⟨Or.inr ⟨k, rfl, rfl⟩, by simp⟩
  hn_dec E := by cases E <;> simp
  Z_add E L h := by
    rw [toyZ_sum, h]
    cases E <;> simp [toyZ]
  Z_mem φ E hP h0 := by
    rcases hP with rfl | ⟨k, rfl, rfl⟩
    · exact absurd rfl h0
    · refine ⟨1, one_pos, ?_⟩
      simp only [toyZ, Complex.ofReal_one, one_mul]
      rw [show (Real.pi : ℂ) * ((k : ℝ) : ℂ) * I = (k : ℂ) * (Real.pi * I) by push_cast; ring,
        Complex.exp_intCast_mul, Complex.exp_pi_mul_I]

/-- The duality `D = RHom(−, ℂ)` of `D^b(pt)`: `ℂ[k] ↦ ℂ[−k]`.

v3: beyond (cf. prop:dual-geometric, l. 3651) -/
def toyDuality : Duality toySlicing where
  D := Option.map Neg.neg
  D_D E := by cases E <;> simp
  D_zero := rfl
  D_shift k E := by
    cases E <;> simp [toySlicing]; ring
  D_hom A B := by
    cases A <;> cases B <;> simp [eq_comm]
  D_tower E L h := by
    change (L.reverse.map (Option.map Neg.neg)).filterMap id = (Option.map Neg.neg E).toList
    have h' : L.filterMap id = E.toList := h
    have h2 : List.filterMap (id ∘ Option.map Neg.neg) L = E.toList.map Neg.neg := by
      rw [← h', List.map_filterMap]; rfl
    rw [List.map_reverse, List.filterMap_reverse, List.filterMap_map, h2]
    cases E <;> simp

/-- `ℂ = ℂ[0]` is the point object: `ℂ^∨ = ℂ[−0]`. It is stable of phase `0`.

v3: beyond (cf. prop:dual-geometric, l. 3651) -/
theorem toy_pt_stable : toySlicing.Stable 0 (some 0) := by
  refine ⟨Or.inr ⟨0, rfl, by simp⟩, by simp [toySlicing], fun A B _ _ ht ↦ ?_⟩
  change [A, B].filterMap id = [0] at ht
  cases A <;> cases B <;> simp at ht ⊢

/-- **`σ^∨` geometric** in the toy model: the point object is `σ^∨`-stable of phase `0 − 0`.

v3: beyond (cf. prop:dual-geometric, l. 3651) -/
theorem toy_dual_geometric :
    (toySlicing.dual toyDuality).Stable ((0 : ℤ) - 0) (some 0) :=
  Slicing.dual_geometric toyDuality (fun _ : Unit ↦ some 0) 0 0 (fun _ ↦ rfl)
    (fun _ ↦ toy_pt_stable) ()

end K3Atoms.DualSlicing
