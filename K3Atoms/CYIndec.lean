module

public import Mathlib

/-!
# Lemma `lem:CY-indec`: no semiorthogonal decomposition of a CY category with `HH⁰ = ℂ`

Supports Lemma `lem:CY-indec` (v3: lem:CY-indec, l. 2379) of arXiv:2608.12191, used in the
introduction (v3: l. 240–243), in Prop. `prop:terminality`(2) (v3: l. 2423–2427) and in two later
passages (v3: l. 3846; l. 4569). In arXiv:2608.12191v4, Prop. `prop:terminality`(2) is restricted
to refinements by semiorthogonal decompositions into admissible subcategories (the refinements of
[HLJR, Prop. 2.21] and the admissible multi-scale decompositions of [RobAug, Def. 3.29]), to
which the lemma applies as stated; the mass-ratio filtration of [HLJR, Thm. 2.30], which it does
not cover, is treated along the glued quantum paths by Lemma `lem:single-scale` and
Prop. `prop:fourfold-single-scale` of v4 (`K3Atoms.SingleMassScale`).

Mathlib has neither triangulated categories with Serre functors nor Hochschild cohomology, so the
lemma is proved in an abstract model whose fields are exactly the facts the paper's proof uses.

## Main definitions

* `HomModel`: objects, a zero object, shifts and the vanishing predicate `Hom(X, Y) = 0`;
* `SerreCat`: in addition, Serre duality with `S ≅ [n]`, as `Hom(X, Y) = 0 ↔ Hom(Y, X[n]) = 0`
  (`Hom(X, Y) ≅ Hom(Y, S X)^∨`);
* `SOD`: `𝒞 = ⟨ℬ, 𝒞'⟩`, two shift-closed full subcategories with `Hom(𝒞', ℬ) = 0`;
* `HH0Data`: the `HH⁰` input of the paper's proof, taken as a hypothesis:
  rings `HH⁰(𝒞)`, `HH⁰(ℬ)`, `HH⁰(𝒞')`; an orthogonal decomposition splits the identity
  functor, so `HH⁰(𝒞) ≅ HH⁰(ℬ) × HH⁰(𝒞')` as rings (`split`); and the identity of a
  subcategory with a nonzero object is a nonzero element of its `HH⁰` (`nontrivial_B`,
  `nontrivial_C'`).

## Main results

* `SOD.orthogonal`: with `S ≅ [n]`, a semiorthogonal pair is orthogonal, `Hom(ℬ, 𝒞'[k]) = 0` for
  all `k` (the displayed Serre-duality step);
* `subsingleton_of_ringEquiv`: a ring isomorphic to a domain (here `ℂ`) is not a product of two
  nonzero rings (the "two orthogonal idempotents" step);
* `cy_indec`: **Lemma `lem:CY-indec`**: if `HH⁰(𝒞) ≅ ℂ`, every semiorthogonal decomposition is
  trivial (one factor has only zero objects);
* consistency: `toyPt` (`D^b(pt)`, indecomposables only, `S = [0]`) with the trivial
  decomposition satisfies every field (`toyPtHH0`, `toyPt_cy_indec`);
* the Serre hypothesis cannot be dropped from the orthogonality step: in `toyA2` (two exceptional
  objects with one morphism, the `A₂` quiver), `⟨ℬ, 𝒞'⟩` is semiorthogonal and not orthogonal
  (`toyA2_not_orthogonal`), and no shift `[n]` is a Serre functor (`toyA2_not_serre`).

## Implementation notes

**Not formalized:** the existence of `HH⁰` and its additivity (the input `HH0Data`), and the fact
that `𝒜_X` is a connected CY2 category (`HH⁰(𝒜_X) = ℂ`, [KuzCY]), which is the hypothesis `hC`
of `cy_indec`. The triangle (generation) axiom of a semiorthogonal decomposition is not used by
the proof and is not a field.

## References

* arXiv:2608.12191 (v3), Lemma `lem:CY-indec`, Prop. `prop:terminality`
* [KuzCY]
-/

@[expose] public section

namespace K3Atoms.CYIndec

universe u v

/-- Objects with shifts and the vanishing predicate `Hom(X, Y) = 0`. -/
structure HomModel where
  /-- Objects of `𝒞` (up to isomorphism). -/
  Obj : Type u
  /-- The zero object. -/
  zero : Obj
  /-- The shift `X ↦ X[k]`. -/
  shift : ℤ → Obj → Obj
  /-- `HomZero X Y`: `Hom(X, Y) = 0`. -/
  HomZero : Obj → Obj → Prop

/-- A triangulated category with Serre functor `S ≅ [n]`.

v3: lem:CY-indec, l. 2379 -/
structure SerreCat extends HomModel.{u} where
  /-- The Calabi–Yau dimension: `S ≅ [n]`. -/
  n : ℤ
  /-- Serre duality `Hom(X, Y) ≅ Hom(Y, S X)^∨ = Hom(Y, X[n])^∨`, at the level of vanishing. -/
  serre : ∀ X Y, HomZero X Y ↔ HomZero Y (shift n X)

/-- A semiorthogonal decomposition `𝒞 = ⟨ℬ, 𝒞'⟩` with `Hom(𝒞', ℬ) = 0` (the paper's convention).

v3: l. 2388–2389 -/
structure SOD (C : HomModel.{u}) where
  /-- Membership in the first factor `ℬ`. -/
  B : C.Obj → Prop
  /-- Membership in the second factor `𝒞'`. -/
  C' : C.Obj → Prop
  /-- `ℬ` is a triangulated subcategory: closed under shifts. -/
  B_shift : ∀ (k : ℤ) X, B X → B (C.shift k X)
  /-- `𝒞'` is closed under shifts. -/
  C'_shift : ∀ (k : ℤ) X, C' X → C' (C.shift k X)
  /-- Semiorthogonality `Hom(𝒞', ℬ) = 0`. -/
  semiorth : ∀ b c, B b → C' c → C.HomZero c b

namespace SOD

variable {C : HomModel.{u}} (D : SOD C)

/-- The decomposition is orthogonal: also `Hom(ℬ, 𝒞'[k]) = 0` for all `k`. -/
def Orthogonal : Prop := ∀ b c, D.B b → D.C' c → ∀ k : ℤ, C.HomZero b (C.shift k c)

/-- The decomposition is trivial: one factor has only zero objects. -/
def Trivial : Prop := (∀ b, D.B b → b = C.zero) ∨ (∀ c, D.C' c → c = C.zero)

end SOD

/-- **Serre duality turns semiorthogonality into orthogonality**: with `S ≅ [n]`,
`Hom(b, c) ≅ Hom(c, b[n])^∨ = 0` for `b ∈ ℬ`, `c ∈ 𝒞'`, and the same for every shift of `c`.

v3: l. 2390–2396 -/
theorem SOD.orthogonal {C : SerreCat.{u}} (D : SOD C.toHomModel) : D.Orthogonal := by
  intro b c hb hc k
  exact (C.serre b _).mpr (D.semiorth _ _ (D.B_shift C.n b hb) (D.C'_shift k c hc))

/-- The `HH⁰` input of the proof, for one decomposition `𝒞 = ⟨ℬ, 𝒞'⟩`.

v3: l. 2396–2400 -/
structure HH0Data {C : HomModel.{u}} (D : SOD C) where
  /-- `HH⁰(𝒞)`. -/
  HC : Type v
  /-- `HH⁰(ℬ)`. -/
  HB : Type v
  /-- `HH⁰(𝒞')`. -/
  HC' : Type v
  ringC : Ring HC
  ringB : Ring HB
  ringC' : Ring HC'
  /-- An orthogonal decomposition splits the identity functor:
  `HH⁰(𝒞) ≅ HH⁰(ℬ) ⊕ HH⁰(𝒞')` as rings. -/
  split : D.Orthogonal → Nonempty (HC ≃+* HB × HC')
  /-- The identity of `ℬ` is a nonzero element of `HH⁰(ℬ)` when `ℬ` has a nonzero object. -/
  nontrivial_B : (∃ b, D.B b ∧ b ≠ C.zero) → Nontrivial HB
  /-- The same for `𝒞'`. -/
  nontrivial_C' : (∃ c, D.C' c ∧ c ≠ C.zero) → Nontrivial HC'

attribute [instance] HH0Data.ringC HH0Data.ringB HH0Data.ringC'

/-- **No product decomposition of a domain**: if `R ≅ A × B` as rings and `R` is a domain, one
of `A`, `B` is the zero ring (`(1, 0)` and `(0, 1)` are orthogonal idempotents).

v3: l. 2399–2400 -/
theorem subsingleton_of_ringEquiv {R A B : Type*} [Ring R] [IsDomain R] [Ring A] [Ring B]
    (e : R ≃+* A × B) : Subsingleton A ∨ Subsingleton B := by
  by_contra h
  rw [not_or, not_subsingleton_iff_nontrivial, not_subsingleton_iff_nontrivial] at h
  obtain ⟨hA, hB⟩ := h
  have hxy : e.symm (1, 0) * e.symm (0, 1) = 0 := by
    rw [← map_mul]; simp
  rcases mul_eq_zero.mp hxy with hx | hy
  · have : ((1, 0) : A × B) = 0 := by simpa using congrArg e hx
    exact one_ne_zero (congrArg Prod.fst this)
  · have : ((0, 1) : A × B) = 0 := by simpa using congrArg e hy
    exact one_ne_zero (congrArg Prod.snd this)

/-- **Lemma `lem:CY-indec`**: a triangulated category with Serre functor `S ≅ [n]`
and `HH⁰(𝒞) = ℂ` has no nontrivial semiorthogonal decomposition. The `HH⁰` facts are the input
`HH0Data`.

v3: lem:CY-indec, l. 2379 -/
theorem cy_indec {C : SerreCat.{u}} (D : SOD C.toHomModel) (H : HH0Data.{u, v} D)
    (hC : Nonempty (H.HC ≃+* ℂ)) : D.Trivial := by
  obtain ⟨eC⟩ := hC
  obtain ⟨e⟩ := H.split D.orthogonal
  have := subsingleton_of_ringEquiv (eC.symm.trans e)
  rcases this with hB | hB
  · left
    intro b hb
    by_contra hne
    have := H.nontrivial_B ⟨b, hb, hne⟩
    exact not_subsingleton H.HB hB
  · right
    intro c hc
    by_contra hne
    have := H.nontrivial_C' ⟨c, hc, hne⟩
    exact not_subsingleton H.HC' hB

/-- The same conclusion from any domain in place of `ℂ` (the proof uses only that `HH⁰(𝒞)` has
no nontrivial idempotents).

v3: beyond (cf. lem:CY-indec, l. 2379) -/
theorem cy_indec_of_domain {C : SerreCat.{u}} (D : SOD C.toHomModel) (H : HH0Data.{u, v} D)
    [IsDomain H.HC] : D.Trivial := by
  obtain ⟨e⟩ := H.split D.orthogonal
  rcases subsingleton_of_ringEquiv e with hB | hB
  · exact Or.inl fun b hb ↦ by_contra fun hne ↦
      have := H.nontrivial_B ⟨b, hb, hne⟩; not_subsingleton H.HB hB
  · exact Or.inr fun c hc ↦ by_contra fun hne ↦
      have := H.nontrivial_C' ⟨c, hc, hne⟩; not_subsingleton H.HC' hB

/-! ### Consistency: `D^b(pt)` -/

/-- `D^b(pt)` on its indecomposable objects: `none` is `0`, `some k` is `ℂ[k]`; `S = id = [0]`. -/
def toyPt : SerreCat.{0} where
  Obj := Option ℤ
  zero := none
  shift k := Option.map (· + k)
  HomZero X Y := ¬ (X = Y ∧ X ≠ none)
  n := 0
  serre X Y := by
    cases X <;> cases Y <;> simp [eq_comm]

/-- The trivial decomposition `⟨𝒞, 0⟩` of `toyPt`. -/
def toyPtSOD : SOD toyPt.toHomModel where
  B _ := True
  C' X := X = none
  B_shift _ _ _ := trivial
  C'_shift k X h := by subst h; rfl
  semiorth b c _ hc := by subst hc; simp [toyPt]

/-- `HH⁰(D^b(pt)) = ℂ`, `HH⁰(0) = 0`: the fields of `HH0Data` hold for the trivial
decomposition. -/
def toyPtHH0 : HH0Data.{0, 0} toyPtSOD where
  HC := ℂ
  HB := ℂ
  HC' := PUnit
  ringC := inferInstance
  ringB := inferInstance
  ringC' := inferInstance
  split _ := ⟨RingEquiv.prodZeroRing ℂ PUnit⟩
  nontrivial_B _ := inferInstance
  nontrivial_C' := by
    rintro ⟨c, hc, hne⟩
    exact absurd hc hne

/-- The consistency model satisfies the conclusion of `cy_indec`.

v3: beyond (cf. lem:CY-indec, l. 2379) -/
theorem toyPt_cy_indec : toyPtSOD.Trivial :=
  cy_indec toyPtSOD toyPtHH0 ⟨RingEquiv.refl ℂ⟩

/-! ### The Serre hypothesis is needed: the `A₂` quiver -/

/-- Two exceptional objects `P = some (false, 0)`, `Q = some (true, 0)` with one morphism
`P → Q` (and their shifts): `Hom(P[k], Q[k]) ≠ 0`, `Hom(Q[k], P[l]) = 0`. -/
def toyA2 : HomModel.{0} where
  Obj := Option (Bool × ℤ)
  zero := none
  shift k := Option.map fun x ↦ (x.1, x.2 + k)
  HomZero X Y := ¬ (X = Y ∧ X ≠ none) ∧ ¬ ∃ k, X = some (false, k) ∧ Y = some (true, k)

/-- `⟨⟨P⟩, ⟨Q⟩⟩` is semiorthogonal (`Hom(Q, P) = 0`). -/
def toyA2SOD : SOD toyA2 where
  B X := ∃ k, X = some (false, k)
  C' X := ∃ k, X = some (true, k)
  B_shift k X := by rintro ⟨l, rfl⟩; exact ⟨l + k, rfl⟩
  C'_shift k X := by rintro ⟨l, rfl⟩; exact ⟨l + k, rfl⟩
  semiorth b c := by
    rintro ⟨l, rfl⟩ ⟨m, rfl⟩
    simp [toyA2]

/-- **The orthogonality step fails without `S ≅ [n]`**: `Hom(P, Q) ≠ 0`.

v3: beyond (cf. l. 2390–2396) -/
theorem toyA2_not_orthogonal : ¬ toyA2SOD.Orthogonal := by
  intro h
  have := h (some (false, 0)) (some (true, 0)) ⟨0, rfl⟩ ⟨0, rfl⟩ 0
  simp [toyA2] at this

/-- No shift is a Serre functor of `toyA2`.

v3: beyond (cf. l. 2390–2396) -/
theorem toyA2_not_serre (n : ℤ) :
    ¬ ∀ X Y, toyA2.HomZero X Y ↔ toyA2.HomZero Y (toyA2.shift n X) := by
  intro h
  have := (h (some (false, 0)) (some (true, 0))).not
  simp [toyA2] at this

end K3Atoms.CYIndec
