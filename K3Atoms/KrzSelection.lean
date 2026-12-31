module

public import Mathlib
public import K3Atoms.Gluing
public import K3Atoms.Centroid

/-!
# What the centroid obstruction excludes: Prop. `prop:krz-selection`

Supports, in arXiv:2608.12191 (v3), Proposition `prop:krz-selection` ("What the centroid
obstruction excludes"; see also Remark `rem:centroid`) and the exact Euler-characteristic
checks it cites.

## Main definitions

* `SelectionData`: the categorical inputs of Prop. `prop:krz-selection`.
* `SelectionData.Points`, `SelectionData.Geometric`: skyscrapers and geometric conditions.
* `SelectionData.Kuz`: the Kuznetsov ordering.
* `SelectionData.KuzGluing`, `SelectionData.KuzGlued`, `SelectionData.KuzGluedConseq`: gluedness
  from the Kuznetsov ordering and the two consequences of it that the proof uses.
* `chi`, `chO`: the Euler pairing on ambient classes of the cubic threefold.

## Main results

* `SelectionData.not_geometric` (the geometric half of Prop. `prop:krz-selection`): if some
  factor is exceptional, no condition in the selection region is geometric.
* `SelectionData.not_kuzGlued` (the Kuznetsov half of Prop. `prop:krz-selection`): if the atom
  factor is not first and `ch O(k)` is not in the span of `ch O(i)`, `i < k`, no condition in the
  selection region is glued from the Kuznetsov ordering. The combinatorial core is
  `strictMono_hit_zero`: the exceptional factors containing `O, …, O(k−1)` are in increasing
  order, so `⟨O⟩` is first.
* `krz_selection_fourfold` (`k = 3`) and `krz_selection_threefold` (`k = 2`): the proposition
  with the Chern-character input discharged by `ch_O3_not_mem_span`, `ch_O2_not_mem_span`
  (`ch O(m) = e^{mh}`), and, for the threefold, the absence of exceptional objects in `Ku(Y)`
  derived from the negative definiteness of `χ` on `K(Ku(Y))_amb` (`ku_no_exceptional_class`).
* `atom_interior_of_centroid`: with `Centroid.centroid_strict`, the atom of the limiting
  decomposition of the natural path on any ray is neither first nor last.
* §K-theory (threefold `Y ⊂ P⁴`, HRR on ambient classes, `∫ h³ = 3`): the Todd class
  `1 + h + 2h²/3 + h³/3` is checked against its defining series (`todd_Y_spec`); the Gram matrix
  of `χ` on `K(Ku(Y))_amb` in the basis `h² − 3`, `h³ − 6h + 9` is `[[−9, 9], [−9, −27]]`
  (`gram_Ku`), these span the classes orthogonal to `O`, `O(1)` (`ku_amb_eq`), the symmetric part
  is negative definite (`chi_Ku_diag`); `χ(O, G_x) = χ(O(1), G_x) = 0`, `χ(G_x, G_x) = −3` for the
  `Ku`-part `G_x` of a skyscraper in `⟨O(−1), Ku(Y), O⟩`, and the same for `K_x` in
  `⟨Ku(Y), O, O(1)⟩` (`Gx_checks`, `Kx_checks`).

### Gluedness and non-vacuity

* `KuzGlued` is gluedness in the sense of `Gluing.GluedHeart` (`KuzGluing`: a glued heart with
  factors `𝒜, ⟨O⟩, …, ⟨O(k−1)⟩`, exact projections, and the factor conditions). The two
  consequences of gluedness that the proof uses form `KuzGluedConseq`, derived by
  `KuzGlued.conseq`; both `not_kuzGluedConseq` and `not_kuzGlued` are proved, and the
  fourfold/threefold statements conclude both.
* Non-vacuity: `toy4` (atom **second**, stable objects `{1}, {2}, {3}, {4}`) satisfies every
  hypothesis of `krz_selection_fourfold` (`toy4_hyps`); `O, O(1), O(2)` are stable there
  (`toy4_O_stable`) and the `σ|_𝒜`-stable `{0}` is not (`toy4_ku_not_stable`), as in the proof.
  `toy1_kuzGlued`: `KuzGlued` holds in a model with the atom first, so it is not vacuous.

## Implementation notes

Mathlib has no derived categories or stability conditions. As in `K3Atoms.Gluing`, the
proposition is proved in an abstract model, `SelectionData`, whose fields are exactly the
categorical inputs of the paper's proof, each documented at the field:

* objects up to isomorphism, shifts, and the predicate `RHom^•(X, Y) = 0`;
* a semiorthogonal decomposition `𝔻 = ⟨𝒟_0, …, 𝒟_k⟩` (position `0` first) with an atom factor
  at position `atom` and exceptional factors `⟨E_e⟩` elsewhere;
* a stability condition `σ` in the selection region of `𝔻`: by Lemma `lem:orth`
  (`Gluing.GluedHeart.orth_stable_iff`, see `sel_of_orth`) every `σ`-stable object lies, up to
  shift, in one factor;
* for "geometric": skyscrapers, Serre duality against them, and the spanning property;
* for "glued from the Kuznetsov ordering `⟨𝒜, O, …, O(k−1)⟩`": the objects `O(i)`, the
  Kuznetsov component `𝒜`, its generation by `σ|_𝒜`-stable objects, Serre duality
  `Hom^•(F, O) ≅ Hom^•(O(k), F)^∨`, and the projection criterion `i^*O(k) = 0 ⇒
  O(k) ∈ ⟨O, …, O(k−1)⟩`.

The key step of Lemma `lem:serre-rotation` (Serre rotation) is
`Gluing.SerreRotation.gluing_condition`.

## References

* arXiv:2608.12191 (v3), Prop. `prop:krz-selection`; Remark `rem:centroid`; Lemmas `lem:orth`,
  `lem:centroid`, `lem:serre-rotation`
-/

@[expose] public section

namespace K3Atoms.KrzSelection

open Finset

universe u

/-! ### Combinatorics -/

/-- An injective map `Fin k → Fin (k+1)` that misses `a` hits every `e ≠ a`. -/
theorem exists_eq_of_injective {k : ℕ} (a : Fin (k + 1)) (p : Fin k → Fin (k + 1))
    (hp : Function.Injective p) (ha : ∀ i, p i ≠ a) (e : Fin (k + 1)) (he : e ≠ a) :
    ∃ i, p i = e := by
  classical
  have hsub : univ.image p ⊆ univ.erase a := by
    intro x hx
    simp only [mem_image, mem_univ, true_and] at hx
    obtain ⟨i, rfl⟩ := hx
    simp [ha i]
  have hcard : (univ.erase a).card ≤ (univ.image p).card := by
    rw [card_image_of_injective _ hp, card_erase_of_mem (mem_univ _)]; simp
  have := eq_of_subset_of_card_le hsub hcard
  have he' : e ∈ univ.image p := by rw [this]; simp [he]
  simpa using he'

/-- **The combinatorial core.** If the `k` exceptional objects lie in factors `p 0 < p 1 < ⋯`
of a decomposition with `k + 1` factors, none of them the atom factor, and the atom factor is
not first, then the first object lies in the first factor.

v3: prop:krz-selection, l. 3500; l. 3538–3542 -/
theorem strictMono_hit_zero {k : ℕ} [NeZero k] (a : Fin (k + 1)) (ha0 : a ≠ 0)
    (p : Fin k → Fin (k + 1)) (hp : StrictMono p) (ha : ∀ i, p i ≠ a) : p 0 = 0 := by
  obtain ⟨i, hi⟩ := exists_eq_of_injective a p hp.injective ha 0 ha0.symm
  have := hp.monotone (Fin.zero_le i)
  rw [hi] at this
  exact le_antisymm this (Fin.zero_le _)

/-! ### The abstract model -/

/-- The categorical input of Prop. `prop:krz-selection`, for a decomposition with `k`
exceptional factors and one atom factor, and a stability condition `σ` in its selection region.

v3: prop:krz-selection, l. 3500 -/
structure SelectionData (k : ℕ) where
  /-- Objects of `D^b(X)` up to isomorphism. -/
  Obj : Type u
  /-- The zero object. -/
  zero : Obj
  /-- The shift `X[n]`. -/
  shift : Obj → ℤ → Obj
  /-- `RHomZero X Y`: `Hom(X, Y[n]) = 0` for all `n`. -/
  RHomZero : Obj → Obj → Prop
  rhom_shift_left : ∀ X Y n, RHomZero (shift X n) Y ↔ RHomZero X Y
  rhom_shift_right : ∀ X Y n, RHomZero X (shift Y n) ↔ RHomZero X Y
  rhom_zero : ∀ Y, RHomZero zero Y
  /-- `id_X ∈ Hom(X, X)`: `RHom^•(X, X) = 0` only for `X = 0`. -/
  rhom_self : ∀ X, RHomZero X X → X = zero
  /-- `InFac X p`: `X` lies in the factor `𝒟_p` of `𝔻 = ⟨𝒟_0, …, 𝒟_k⟩`. -/
  InFac : Obj → Fin (k + 1) → Prop
  /-- The position of the atom factor `𝒟_atom ≃ 𝒜_X` (or `Ku(Y)`). -/
  atom : Fin (k + 1)
  /-- The generator `E_e` of the exceptional factor at position `e ≠ atom`. -/
  gen : Fin (k + 1) → Obj
  gen_mem : ∀ e, InFac (gen e) e
  /-- Semiorthogonality: `Hom^•(𝒟_p, 𝒟_q) = 0` for `q < p`. -/
  semiorth : ∀ {X Y p q}, InFac X p → InFac Y q → q < p → RHomZero X Y
  /-- `Exceptional X`: `X` is an exceptional object. -/
  Exceptional : Obj → Prop
  /-- The atom factor contains no exceptional object (fourfold: `𝒜_X` is CY2, so
  `ext²(E, E) = ext⁰(E, E) ≥ 1`; threefold: `ku_no_exceptional_class`). -/
  atom_no_exc : ∀ X, Exceptional X → ¬ InFac X atom
  /-- `σ`-stability. -/
  Stable : Obj → Prop
  stable_ne : ∀ X, Stable X → X ≠ zero
  /-- `⟨E⟩ ≃ D^b(pt)`: a stable (hence indecomposable) object of an exceptional factor is a
  shift of its generator. -/
  exc_stable : ∀ {X e}, e ≠ atom → Stable X → InFac X e → ∃ n, X = shift (gen e) n
  /-- **`σ` is in the selection region** (Lemma `lem:orth`): every `σ`-stable object lies in a
  single factor (`sel_of_orth`). -/
  sel : ∀ X, Stable X → ∃ p, InFac X p

namespace SelectionData

variable {k : ℕ} (D : SelectionData.{u} k)

/-- If `RHom^•(E, E) = 0` for `E = X[n] = Y[m]`, then `X = 0`; in particular a stable object is
never a shift of the generator `RHom`-orthogonal to it. -/
theorem shift_gen_contra {X : D.Obj} {e : Fin (k + 1)} {n : ℤ} (hX : D.Stable X)
    (hXe : X = D.shift (D.gen e) n) {Y : D.Obj} {m : ℤ} (hY : Y = D.shift (D.gen e) m)
    (h : D.RHomZero Y X) : False := by
  rw [hXe, hY, D.rhom_shift_left, D.rhom_shift_right] at h
  have h0 := D.rhom_self _ h
  apply D.stable_ne X hX
  have : D.RHomZero X X := by
    rw [hXe, D.rhom_shift_left, D.rhom_shift_right, h0]; exact D.rhom_zero _
  exact D.rhom_self X this

/-! #### Geometric conditions -/

/-- Skyscrapers and the facts about them that the geometric half of the proof uses.

v3: l. 3524–3532 -/
structure Points where
  /-- The points of `X`. -/
  Pt : Type u
  /-- The skyscraper sheaf `k(x)` of a point. -/
  sky : Pt → D.Obj
  /-- `k(x)` is not exceptional, so not a shift of an exceptional generator. -/
  sky_ne_shift : ∀ x e n, e ≠ D.atom → sky x ≠ D.shift (D.gen e) n
  /-- Serre duality: `Hom^•(k(x), E) ≅ Hom^{dim−•}(E, k(x))^∨`. -/
  serre : ∀ X x, D.RHomZero (sky x) X → D.RHomZero X (sky x)
  /-- Skyscrapers span: `RHom^•(E, k(x)) = 0` for all `x` forces `E = 0`. -/
  spanning : ∀ X, (∀ x, D.RHomZero X (sky x)) → X = D.zero

/-- `σ` is geometric: every skyscraper is `σ`-stable. The common-phase condition is omitted; this
only strengthens `not_geometric`.

v3: l. 1044–1046 -/
def Geometric (P : D.Points) : Prop := ∀ x, D.Stable (P.sky x)

/-- **Prop. `prop:krz-selection`, first half.** If some factor is exceptional
(`E_e ≠ 0`), no stability condition in the selection region is geometric.

v3: prop:krz-selection, l. 3500; l. 3524–3532 -/
theorem not_geometric (P : D.Points) {e : Fin (k + 1)} (he : e ≠ D.atom)
    (hgen : D.gen e ≠ D.zero) : ¬ D.Geometric P := by
  intro hgeo
  apply hgen
  apply P.spanning
  intro x
  obtain ⟨q, hq⟩ := D.sel _ (hgeo x)
  rcases lt_trichotomy q e with h | h | h
  · exact D.semiorth (D.gen_mem e) hq h
  · subst h
    obtain ⟨n, hn⟩ := D.exc_stable he (hgeo x) hq
    exact absurd hn (P.sky_ne_shift x q n he)
  · exact P.serre _ x (D.semiorth hq (D.gen_mem e) h)

/-! #### Conditions glued from the Kuznetsov ordering -/

/-- The Kuznetsov ordering `⟨𝒜, O, O(1), …, O(k−1)⟩` and the facts about it that the proof uses.
`O j` is `O(j)` for `j ≤ k`; `O (Fin.last k) = O(k)` enters only through Serre duality and its
Chern character.

v3: prop:krz-selection, l. 3500; eq:kuzSOD, l. 2335 -/
structure Kuz where
  /-- The objects `O(j)`, `j ≤ k`. -/
  O : Fin (k + 1) → D.Obj
  O_exc : ∀ i : Fin k, D.Exceptional (O i.castSucc)
  /-- `Hom(O(i), O(j)) ≠ 0` for `i < j`. -/
  O_hom : ∀ i j : Fin k, i < j → ¬ D.RHomZero (O i.castSucc) (O j.castSucc)
  /-- `⟨O, …, O(k−1)⟩` is an exceptional collection: `RHom^•(O(j), O(i)) = 0` for `i < j`. -/
  O_coll : ∀ i j : Fin k, i < j → D.RHomZero (O j.castSucc) (O i.castSucc)
  /-- The Kuznetsov component `𝒜 = ⟨O, …, O(k−1)⟩^⊥`. -/
  InKu : D.Obj → Prop
  ku_orth : ∀ (i : Fin k) F, InKu F → D.RHomZero (O i.castSucc) F
  /-- `σ|_𝒜`-stability. -/
  StableKu : D.Obj → Prop
  stableKu_mem : ∀ F, StableKu F → InKu F
  /-- `𝒜` is generated by its `σ|_𝒜`-stable objects (Harder–Narasimhan filtrations). -/
  ku_gen : (∀ F, StableKu F → D.RHomZero F (O 0)) → ∀ F, InKu F → D.RHomZero F (O 0)
  /-- Serre duality `S = ⊗O(−k)[dim]`: `Hom^•(F, O) ≅ Hom^{dim−•}(O(k), F)^∨`. -/
  serre : ∀ F, InKu F → D.RHomZero F (O 0) → D.RHomZero (O (Fin.last k)) F
  /-- `O(k) ∈ ⟨O, …, O(k−1)⟩` (its projection `i^*O(k)` to `𝒜` vanishes). -/
  InSpan : Prop
  proj_zero : (∀ F, InKu F → D.RHomZero (O (Fin.last k)) F) → InSpan
  /-- The Chern character, as coefficients of `hʲ` on the ambient classes. -/
  ch : D.Obj → ℕ → ℚ
  /-- `ch` is additive on the triangulated subcategory `⟨O, …, O(k−1)⟩`. -/
  ch_span : InSpan → ∃ c : Fin k → ℚ, ∀ m, ch (O (Fin.last k)) m = ∑ i, c i * ch (O i.castSucc) m

/-- The two consequences of gluedness that the proof uses: the `O(i)` are `σ`-stable (they are
the simple objects of the exceptional factor hearts), and the `σ|_𝒜`-stable objects are
`σ`-stable (in a glued heart each factor heart is closed under subobjects and quotients). They
are derived from `KuzGlued` by `KuzGlued.conseq`.

v3: l. 3534–3545 -/
def KuzGluedConseq (K : D.Kuz) : Prop :=
  (∀ i : Fin k, D.Stable (K.O i.castSucc)) ∧ ∀ F, K.StableKu F → D.Stable F

/-- **`σ` glued from the Kuznetsov ordering** `⟨𝒜, O, O(1), …, O(k−1)⟩`, with the gluing notion of
`Gluing.GluedHeart`: factor `0` is `𝒜` (with `σ_0 = σ|_𝒜`) and factor `i + 1` is `⟨O(i)⟩`.

* `M`: the heart of `σ`, glued from the factor hearts `𝒜_0, …, 𝒜_k` (`Gluing.GluedHeart`,
  including the gluing condition `Hom^{≤0}(𝒜_i, 𝒜_j) = 0` for `i < j`);
* `P`: the projections to the factors are exact on it (`Gluing.GluedHeart.ExactProj`);
* `stable_of_heart`: a stable object of the heart, and every shift of it, is `σ`-stable;
* `stableKu_heart`: a `σ|_𝒜`-stable object is a shift of a `σ_0`-stable object of `𝒜_0`;
* `O_simple`: the condition `σ_{i+1}` on `⟨O(i)⟩ ≃ D^b(pt)` has heart `⟨O(i)[k_i]⟩`, whose simple
  object `O(i)[k_i]` is `σ_{i+1}`-stable.

Every `σ` glued from the Kuznetsov ordering carries these data. The rest of the gluing data
(that `𝒜_0 ⊂ 𝒜` and `𝒜_{i+1} ⊂ ⟨O(i)⟩`, that `Z = ∑ Z_i`, the converse identifications) is not
used and is omitted; omitting it makes `KuzGlued` weaker and `not_kuzGlued` stronger.

v3: prop:krz-selection, l. 3500; eq:kuzSOD, l. 2335 -/
structure KuzGluing (K : D.Kuz) where
  /-- The glued heart of `σ`, with factor hearts `𝒜_0, …, 𝒜_k`. -/
  M : Gluing.GluedHeart.{u} (Fin (k + 1))
  /-- The exact projections to the factor hearts. -/
  P : M.ExactProj
  /-- The embedding of the objects of the heart into `𝔻`. -/
  emb : M.Obj → D.Obj
  stable_of_heart : ∀ X n, M.StableA X → D.Stable (D.shift (emb X) n)
  stableKu_heart : ∀ F, K.StableKu F → ∃ X n, M.StableI 0 X ∧ F = D.shift (emb X) n
  O_simple : ∀ i : Fin k, ∃ X n, M.StableI i.succ X ∧ K.O i.castSucc = D.shift (emb X) n

/-- `σ` is glued from the Kuznetsov ordering (see `KuzGluing`).

v3: prop:krz-selection, l. 3500 -/
def KuzGlued (K : D.Kuz) : Prop := Nonempty (D.KuzGluing K)

/-- **Gluedness implies the two consequences** used in the proof: by
`Gluing.GluedHeart.stableA_of_stableI` (the factor hearts are closed under subobjects because the
projections are exact), the simple objects `O(i)[k_i]` of the exceptional factor hearts and the
`σ_0`-stable objects of `𝒜_0` are stable in the glued heart, hence `σ`-stable.

v3: l. 3542–3545 -/
theorem KuzGlued.conseq {K : D.Kuz} (h : D.KuzGlued K) : D.KuzGluedConseq K := by
  obtain ⟨G⟩ := h
  refine ⟨fun i ↦ ?_, fun F hF ↦ ?_⟩
  · obtain ⟨X, n, hX, hO⟩ := G.O_simple i
    rw [hO]; exact G.stable_of_heart X n (Gluing.GluedHeart.stableA_of_stableI G.P hX)
  · obtain ⟨X, n, hX, rfl⟩ := G.stableKu_heart F hF
    exact G.stable_of_heart X n (Gluing.GluedHeart.stableA_of_stableI G.P hX)

/-- **Prop. `prop:krz-selection`, second half, for the consequences of gluedness.** If the atom
factor is not first and `ch O(k)` is not in the span of `ch O(i)`, `i < k`, then the two
consequences of gluedness `KuzGluedConseq` fail for every `σ` in the selection region of `𝔻`.

v3: prop:krz-selection, l. 3500; l. 3534–3552 -/
theorem not_kuzGluedConseq [NeZero k] (K : D.Kuz) (hatom : D.atom ≠ 0)
    (hch : ¬ ∃ c : Fin k → ℚ, ∀ m,
      K.ch (K.O (Fin.last k)) m = ∑ i, c i * K.ch (K.O i.castSucc) m) :
    ¬ D.KuzGluedConseq K := by
  rintro ⟨hO, hKu⟩
  -- 1–2: each `O(i)` is a shift of the generator of an exceptional factor `p i`
  have h1 : ∀ i : Fin k, ∃ p, p ≠ D.atom ∧ D.InFac (K.O i.castSucc) p ∧
      ∃ n, K.O i.castSucc = D.shift (D.gen p) n := by
    intro i
    obtain ⟨p, hp⟩ := D.sel _ (hO i)
    have hpa : p ≠ D.atom := fun h ↦ D.atom_no_exc _ (K.O_exc i) (h ▸ hp)
    exact ⟨p, hpa, hp, D.exc_stable hpa (hO i) hp⟩
  choose p hpa hpm n hn using h1
  -- the factors are in increasing order
  have hmono : StrictMono p := by
    intro i j hij
    rcases lt_trichotomy (p i) (p j) with h | h | h
    · exact h
    · exact (D.shift_gen_contra (hO i) (hn i) (h ▸ hn j) (K.O_coll i j hij)).elim
    · exact absurd (D.semiorth (hpm i) (hpm j) h) (K.O_hom i j hij)
  -- 3: the atom is not first, so `⟨O⟩` is first
  have hp0 : p 0 = 0 := strictMono_hit_zero D.atom hatom p hmono hpa
  -- 4: the `σ|_𝒜`-stable objects lie in the atom factor, after `⟨O⟩`
  have h4 : ∀ F, K.StableKu F → D.RHomZero F (K.O 0) := by
    intro F hF
    obtain ⟨q, hq⟩ := D.sel _ (hKu F hF)
    by_cases hqa : q = D.atom
    · subst hqa
      have h0 : (0 : Fin k).castSucc = 0 := rfl
      have := D.semiorth hq (hpm 0) (by rw [hp0]; exact Fin.pos_iff_ne_zero.mpr hatom)
      rwa [h0] at this
    · obtain ⟨m, hm⟩ := D.exc_stable hqa (hKu F hF) hq
      obtain ⟨i, hi⟩ := exists_eq_of_injective D.atom p hmono.injective hpa q hqa
      exact (D.shift_gen_contra (hKu F hF) hm (hi ▸ hn i)
        (K.ku_orth i F (K.stableKu_mem F hF))).elim
  -- 5: Serre duality, the projection criterion, and the Chern character
  have h5 := K.proj_zero fun F hF ↦ K.serre F hF (K.ku_gen h4 F hF)
  exact hch (K.ch_span h5)

/-- **Prop. `prop:krz-selection`, second half.** If the atom factor is not first and `ch O(k)` is
not in the span of `ch O(i)`, `i < k`, then no stability condition in the selection region of `𝔻`
is glued from the Kuznetsov ordering.

v3: prop:krz-selection, l. 3500 -/
theorem not_kuzGlued [NeZero k] (K : D.Kuz) (hatom : D.atom ≠ 0)
    (hch : ¬ ∃ c : Fin k → ℚ, ∀ m,
      K.ch (K.O (Fin.last k)) m = ∑ i, c i * K.ch (K.O i.castSucc) m) :
    ¬ D.KuzGlued K := fun h ↦ D.not_kuzGluedConseq K hatom hch h.conseq

end SelectionData

/-! ### The selection region from Lemma `lem:orth` -/

/-- `SelectionData.sel` from `Gluing.GluedHeart.orth_stable_iff`: if the heart of `σ` is a
`GluedHeart` satisfying the hypothesis of Lemma `lem:orth`, its objects embed in `𝒟_i` when they
lie in `𝒜_i`, and every `σ`-stable object is a shift of a `σ`-stable object of the heart, then
every `σ`-stable object lies in one factor.

v3: lem:orth, l. 1288; l. 3522–3524 -/
theorem sel_of_orth {k : ℕ} (M : Gluing.GluedHeart.{u} (Fin (k + 1))) (hyp : M.OrthHyp)
    {Obj : Type*} (InFac : Obj → Fin (k + 1) → Prop) (shift : Obj → ℤ → Obj)
    (Stable : Obj → Prop) (emb : M.Obj → Obj)
    (hmem : ∀ X i, M.mem X i → InFac (emb X) i)
    (hshift : ∀ X i n, InFac X i → InFac (shift X n) i)
    (hstab : ∀ Y, Stable Y → ∃ X n, M.StableA X ∧ Y = shift (emb X) n) :
    ∀ Y, Stable Y → ∃ i, InFac Y i := by
  intro Y hY
  obtain ⟨X, n, hX, rfl⟩ := hstab Y hY
  obtain ⟨i, hi⟩ := (M.orth_stable_iff hyp).mp hX
  exact ⟨i, hshift _ i n (hmem X i hi.1)⟩

/-! ### The atom is interior (Lemma `lem:centroid`) -/

/-- **With Lemma `lem:centroid`.** If the limiting decomposition of the natural path on the ray
`θ` places the exceptional factors of negative slope before the atom and those of positive slope
after it, then the atom is neither first nor last; so Prop. `prop:krz-selection` applies.

v3: lem:centroid, l. 3474; l. 3559–3564 -/
theorem atom_interior_of_centroid (θ : ℝ) (pos : Fin 3 → Fin 4) (apos : Fin 4)
    (hneg : ∀ j, Centroid.slope j θ < 0 → pos j < apos)
    (hposi : ∀ j, 0 < Centroid.slope j θ → apos < pos j) : apos ≠ 0 ∧ apos ≠ Fin.last 3 := by
  obtain ⟨i, j, hi, hj⟩ := Centroid.centroid_strict θ
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have := hneg i hi; rw [h] at this; exact absurd this (Fin.not_lt_zero _)
  · have := hposi j hj; rw [h] at this; exact absurd this (not_lt.mpr (Fin.le_last _))

/-! ### Chern characters: `O(k) ∉ ⟨O, …, O(k−1)⟩` -/

/-- Fourfold: `ch O(3) = e^{3h}` is not in the span of `ch O(i) = e^{ih}`, `i = 0, 1, 2`
(coefficients of `h⁰, …, h³`).

v3: l. 3552–3554 -/
theorem ch_O3_not_mem_span (ch : ℕ → ℕ → ℚ) (hch : ∀ j m, ch j m = (j : ℚ) ^ m / m.factorial) :
    ¬ ∃ c : Fin 3 → ℚ, ∀ m, ch 3 m = ∑ i : Fin 3, c i * ch i m := by
  rintro ⟨c, hc⟩
  have e1 := hc 1
  have e2 := hc 2
  have e3 := hc 3
  simp only [hch, Fin.sum_univ_three] at e1 e2 e3
  norm_num [Nat.factorial] at e1 e2 e3
  linarith

/-- Threefold: `ch O(2)` is not in the span of `ch O`, `ch O(1)`.

v3: l. 3556–3557 -/
theorem ch_O2_not_mem_span (ch : ℕ → ℕ → ℚ) (hch : ∀ j m, ch j m = (j : ℚ) ^ m / m.factorial) :
    ¬ ∃ c : Fin 2 → ℚ, ∀ m, ch 2 m = ∑ i : Fin 2, c i * ch i m := by
  rintro ⟨c, hc⟩
  have e1 := hc 1
  have e2 := hc 2
  simp only [hch, Fin.sum_univ_two] at e1 e2
  norm_num [Nat.factorial] at e1 e2
  linarith

/-! ### K-theory of the cubic threefold (HRR on ambient classes) -/

/-- Truncated product of coefficient sequences: `(f g)ₘ = ∑_{j ≤ m} f_j g_{m−j}`. -/
def tmul (f g : ℕ → ℚ) (m : ℕ) : ℚ := ∑ j ∈ range (m + 1), f j * g (m - j)

/-- A class `c₀ + c₁h + c₂h² + c₃h³` on the threefold (`h⁴ = 0`). -/
def cls (c₀ c₁ c₂ c₃ : ℚ) : ℕ → ℚ
  | 0 => c₀
  | 1 => c₁
  | 2 => c₂
  | 3 => c₃
  | _ => 0

/-- `x/(1 − e^{−x}) = 1 + x/2 + x²/12 − x⁴/720 + O(x⁶)`. -/
def toddSeries : ℕ → ℚ
  | 0 => 1
  | 1 => 1 / 2
  | 2 => 1 / 12
  | 4 => -1 / 720
  | _ => 0

/-- `1 − e^{−x}`, coefficients. -/
def oneSubExpNeg (m : ℕ) : ℚ := if m = 0 then 0 else -(-1 : ℚ) ^ m / m.factorial

/-- `toddSeries` is `x/(1 − e^{−x})` through `x⁵`. -/
theorem toddSeries_spec : ∀ m ≤ 5, tmul toddSeries oneSubExpNeg m = if m = 1 then 1 else 0 := by
  intro m hm
  interval_cases m <;>
    simp [tmul, sum_range_succ, toddSeries, oneSubExpNeg, Nat.factorial] <;> norm_num

/-- The Todd class of the cubic threefold `Y ⊂ P⁴`: `td_Y = td(P⁴)|_Y / td(O(3))|_Y`, i.e.
`(h/(1 − e^{−h}))⁵ / (3h/(1 − e^{−3h}))`, truncated at `h⁴`.

v3: beyond (cf. l. 3554–3557) -/
def toddY : ℕ → ℚ := cls 1 1 (2 / 3) (1 / 3)

/-- The series `f(3x)`. -/
def scale3 (f : ℕ → ℚ) (m : ℕ) : ℚ := 3 ^ m * f m

/-- **The Todd class is right:** `td_Y · (3h/(1 − e^{−3h})) = (h/(1 − e^{−h}))⁵` mod `h⁴`.

v3: beyond (cf. l. 3554–3557) -/
theorem todd_Y_spec : ∀ m ≤ 3,
    tmul toddY (scale3 toddSeries) m =
      tmul toddSeries (tmul toddSeries (tmul toddSeries (tmul toddSeries toddSeries))) m := by
  intro m hm
  interval_cases m <;>
    simp [tmul, sum_range_succ, toddY, cls, scale3, toddSeries] <;> norm_num

/-- `ch(E^∨)` for an ambient class: `h ↦ −h`. -/
def dual (a : ℕ → ℚ) (m : ℕ) : ℚ := (-1) ^ m * a m

/-- HRR on `Y`: `χ(E, F) = ∫_Y ch(E)^∨ ch(F) td_Y`, `∫_Y h³ = 3`. -/
def chi (a b : ℕ → ℚ) : ℚ := 3 * tmul (tmul (dual a) b) toddY 3

/-- `ch O(m) = e^{mh}`. -/
def chO (m : ℚ) : ℕ → ℚ := cls 1 m (m ^ 2 / 2) (m ^ 3 / 6)

/-- The class of a point: `h³/3`. -/
def pt : ℕ → ℚ := cls 0 0 0 (1 / 3)

/-- Linear combinations of classes. -/
def lc (x y : ℚ) (a b : ℕ → ℚ) (m : ℕ) : ℚ := x * a m + y * b m

/-- The first element `h² − 3` of the basis of `K(Ku(Y))_amb`. -/
def kb₁ : ℕ → ℚ := cls (-3) 0 1 0
/-- The second element `h³ − 6h + 9` of the basis of `K(Ku(Y))_amb`. -/
def kb₂ : ℕ → ℚ := cls 9 (-6) 0 1

theorem chi_cls (a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ : ℚ) :
    chi (cls a₀ a₁ a₂ a₃) (cls b₀ b₁ b₂ b₃)
      = 3 * (a₀ * b₀ / 3 + (a₀ * b₁ - a₁ * b₀) * 2 / 3 + (a₀ * b₂ - a₁ * b₁ + a₂ * b₀)
          + (a₀ * b₃ - a₁ * b₂ + a₂ * b₁ - a₃ * b₀)) := by
  simp [chi, tmul, sum_range_succ, dual, toddY, cls]
  ring

/-- `χ(O, O(i))` on `Y`, `i = −2, …, 2`: `−1, 0, 1, 5, 15`.

v3: beyond (cf. l. 3554–3557) -/
theorem chi_O_table :
    chi (chO 0) (chO (-2)) = -1 ∧ chi (chO 0) (chO (-1)) = 0 ∧ chi (chO 0) (chO 0) = 1 ∧
      chi (chO 0) (chO 1) = 5 ∧ chi (chO 0) (chO 2) = 15 := by
  simp only [chO, chi_cls]; norm_num

/-- `h² − 3` and `h³ − 6h + 9` lie in `K(Ku(Y))_amb = ⟨O, O(1)⟩^⊥`.

v3: beyond (cf. l. 2875–2879) -/
theorem kb_mem : chi (chO 0) kb₁ = 0 ∧ chi (chO 1) kb₁ = 0 ∧ chi (chO 0) kb₂ = 0 ∧
    chi (chO 1) kb₂ = 0 := by
  simp only [chO, kb₁, kb₂, chi_cls]; norm_num

/-- They span it: an ambient class orthogonal to `O`, `O(1)` is `a₂ kb₁ + a₃ kb₂`.

v3: beyond (cf. l. 2875–2879) -/
theorem ku_amb_eq (a₀ a₁ a₂ a₃ : ℚ) (h0 : chi (chO 0) (cls a₀ a₁ a₂ a₃) = 0)
    (h1 : chi (chO 1) (cls a₀ a₁ a₂ a₃) = 0) :
    a₀ = -3 * a₂ + 9 * a₃ ∧ a₁ = -6 * a₃ := by
  simp only [chO, chi_cls] at h0 h1
  constructor <;> linarith

/-- **The Gram matrix of `χ` on `K(Ku(Y))_amb`** in the basis `kb₁`, `kb₂`:
`[[−9, 9], [−9, −27]]`.

v3: beyond (cf. l. 2875–2879) -/
theorem gram_Ku : chi kb₁ kb₁ = -9 ∧ chi kb₁ kb₂ = 9 ∧ chi kb₂ kb₁ = -9 ∧ chi kb₂ kb₂ = -27 := by
  simp only [kb₁, kb₂, chi_cls]; norm_num

/-- **The symmetric part is negative definite:** `χ(v, v) = −9x² − 27y²` for
`v = x kb₁ + y kb₂`.

v3: l. 3554–3557 -/
theorem chi_Ku_diag (x y : ℚ) :
    chi (cls (-3 * x + 9 * y) (-6 * y) x y) (cls (-3 * x + 9 * y) (-6 * y) x y)
      = -9 * x ^ 2 - 27 * y ^ 2 := by
  rw [chi_cls]; ring

/-- **`Ku(Y)` has no exceptional classes:** `χ(v, v) ≠ 1` on `K(Ku(Y))_amb`.

v3: l. 3554–3557 -/
theorem ku_no_exceptional_class (a₀ a₁ a₂ a₃ : ℚ) (h0 : chi (chO 0) (cls a₀ a₁ a₂ a₃) = 0)
    (h1 : chi (chO 1) (cls a₀ a₁ a₂ a₃) = 0) : chi (cls a₀ a₁ a₂ a₃) (cls a₀ a₁ a₂ a₃) ≠ 1 := by
  obtain ⟨ha₀, ha₁⟩ := ku_amb_eq a₀ a₁ a₂ a₃ h0 h1
  rw [ha₀, ha₁, chi_Ku_diag]
  nlinarith [sq_nonneg a₂, sq_nonneg a₃]

/-- `ch G_x = pt − ch O + ch O(−1)`: the `Ku`-part of `k(x)` in `⟨O(−1), Ku(Y), O⟩` (sub `O`,
quotient `O(−1)[3]`). -/
def Gx : ℕ → ℚ := fun m ↦ pt m - chO 0 m + chO (-1) m

/-- `ch K_x = pt − ch O(1) + 4 ch O`: the `Ku`-part of `k(x)` in `⟨Ku(Y), O, O(1)⟩` (sub `O(1)`,
then `O[1]⁴`). -/
def Kx : ℕ → ℚ := fun m ↦ pt m - chO 1 m + 4 * chO 0 m

theorem Gx_eq : Gx = cls 0 (-1) (1 / 2) (1 / 6) := by
  funext m; rcases m with _ | _ | _ | _ | m <;> simp [Gx, pt, chO, cls]; norm_num

theorem Kx_eq : Kx = cls 3 (-1) (-1 / 2) (1 / 6) := by
  funext m; rcases m with _ | _ | _ | _ | m <;> simp [Kx, pt, chO, cls] <;> norm_num

/-- **`⟨O(−1), Ku(Y), O⟩`:** `χ(O, G_x) = χ(O(1), G_x) = 0`, `χ(G_x, G_x) = −3`.

v3: beyond (cf. l. 3594–3601) -/
theorem Gx_checks : chi (chO 0) Gx = 0 ∧ chi (chO 1) Gx = 0 ∧ chi Gx Gx = -3 := by
  rw [Gx_eq]; simp only [chO, chi_cls]; norm_num

/-- **`⟨Ku(Y), O, O(1)⟩`:** `χ(O, K_x) = χ(O(1), K_x) = 0`, `χ(K_x, K_x) = −3`.

v3: beyond (cf. l. 3594–3601) -/
theorem Kx_checks : chi (chO 0) Kx = 0 ∧ chi (chO 1) Kx = 0 ∧ chi Kx Kx = -3 := by
  rw [Kx_eq]; simp only [chO, chi_cls]; norm_num


/-! ### Consistency: a toy model

Objects are subsets of the four positions (`zero = ∅`, shifts trivial),
`RHom^•(X, Y) = 0` iff no `a ∈ X`, `b ∈ Y` have `a ≤ b`, and `X ∈ 𝒟_p` iff `X ⊆ {p}`. With the
atom first, the trivial stability condition (no stable objects), one "skyscraper" `univ` and
`O(i) = {i + 1}`, all fields of `SelectionData`, `Points` and `Kuz` hold, so these structures are
not vacuous. (Here the atom is first, so Prop. `prop:krz-selection` does not apply.) -/

/-- The toy decomposition.

v3: beyond (cf. prop:krz-selection, l. 3500) -/
abbrev toy : SelectionData.{0} 3 where
  Obj := Finset (Fin 4)
  zero := ∅
  shift X _ := X
  RHomZero X Y := ∀ a ∈ X, ∀ b ∈ Y, ¬ a ≤ b
  rhom_shift_left _ _ _ := Iff.rfl
  rhom_shift_right _ _ _ := Iff.rfl
  rhom_zero _ := by simp
  rhom_self X h := by
    ext a; simp only [Finset.notMem_empty, iff_false]; intro ha; exact h a ha a ha le_rfl
  InFac X p := X ⊆ {p}
  atom := 0
  gen e := {e}
  gen_mem _ := subset_rfl
  semiorth := by
    intro X Y p q hX hY hqp a ha b hb
    rw [Finset.mem_singleton.mp (hX ha), Finset.mem_singleton.mp (hY hb)]
    exact not_le.mpr hqp
  Exceptional X := X.Nonempty ∧ (0 : Fin 4) ∉ X
  atom_no_exc := by
    rintro X ⟨⟨a, ha⟩, h0⟩ hX
    exact h0 (Finset.mem_singleton.mp (hX ha) ▸ ha)
  Stable _ := False
  stable_ne _ h := h.elim
  exc_stable _ h _ := h.elim
  sel _ h := h.elim

/-- Points of the toy model: one skyscraper, `univ`. -/
def toyPoints : toy.Points where
  Pt := Unit
  sky _ := Finset.univ
  sky_ne_shift _ e _ _ := by
    intro h
    have h' : (Finset.univ : Finset (Fin 4)) = {e} := h
    have : (e + 1 : Fin 4) ∈ ({e} : Finset (Fin 4)) := h' ▸ Finset.mem_univ _
    rw [Finset.mem_singleton] at this
    have key : ∀ e : Fin 4, e + 1 ≠ e := by decide
    exact key e this
  serre X _ h := by
    intro a ha b _
    exact absurd le_rfl (h a (Finset.mem_univ a) a ha)
  spanning X h := by
    ext a; simp only [Finset.notMem_empty, iff_false]; intro ha
    exact h () a ha a (Finset.mem_univ a) le_rfl

/-- The Kuznetsov data of the toy model, with `O(i) = {i + 1}`. -/
def toyKuz : toy.Kuz where
  O j := {j + 1}
  O_exc i := by
    refine ⟨Finset.singleton_nonempty _, ?_⟩
    simp only [Finset.mem_singleton]; revert i; decide
  O_hom i j hij := by
    intro h
    apply h _ (Finset.mem_singleton_self _) _ (Finset.mem_singleton_self _)
    revert hij; revert i j; decide
  O_coll i j hij := by
    intro a ha b hb
    rw [Finset.mem_singleton.mp ha, Finset.mem_singleton.mp hb]
    have key : ∀ i j : Fin 3, i < j → ¬ (j.castSucc + 1 : Fin 4) ≤ i.castSucc + 1 := by decide
    exact key i j hij
  InKu F := F ⊆ {0}
  ku_orth i F hF := by
    intro a ha b hb
    rw [Finset.mem_singleton.mp ha, Finset.mem_singleton.mp (hF hb)]
    have key : ∀ i : Fin 3, ¬ (i.castSucc + 1 : Fin 4) ≤ 0 := by decide
    exact key i
  StableKu F := F = {0}
  stableKu_mem F hF := hF ▸ subset_rfl
  ku_gen h := by
    have := h {0} rfl 0 (Finset.mem_singleton_self _) 1 (by decide)
    exact absurd (by decide) this
  serre F hF h := by
    intro a _ b hb
    have hb0 : b = 0 := Finset.mem_singleton.mp (hF hb)
    subst hb0
    exact absurd (by decide) (h 0 hb 1 (Finset.mem_singleton_self _))
  InSpan := True
  proj_zero _ := trivial
  ch _ _ := 0
  ch_span _ := ⟨0, fun _ ↦ by simp⟩

/-! ### Non-vacuity: a toy model with the atom not first

Objects are subsets of the five points `0 < 1 < 2 < 3 < 4` (`zero = ∅`, shifts trivial) and
`RHom^•(X, Y) = 0` iff no `a ∈ X`, `b ∈ Y` have `a ≤ b`, as in `toy`. The decomposition `𝔻` has
the four factors `{0, 1}`, `{2}`, `{3}`, `{4}` with the **atom second** (`atom = 1`, the factor
`{2}`), and the stable objects are `{1}`, `{2}`, `{3}`, `{4}`. The Kuznetsov data are `𝒜 = ⟨{0}⟩`,
`O = {1}`, `O(1) = {3}`, `O(2) = {4}`, `O(3) = {0}`, with `ch O(j) = e^{jh}`. All hypotheses of
`krz_selection_fourfold` hold (`toy4_hyps`), so its conclusion is not obtained from inconsistent
hypotheses. It is not trivial either: `O, O(1), O(2)` are `σ`-stable (`toy4_O_stable`), so the
first half of `KuzGluedConseq` holds, and gluedness fails exactly as in the paper's proof, because
the `σ|_𝒜`-stable object `{0}` is not `σ`-stable (`toy4_ku_not_stable`). -/

/-- The factor of a point of `{0, …, 4}`: `0, 1 ↦ 0`, `2 ↦ 1` (the atom), `3 ↦ 2`, `4 ↦ 3`. -/
def toy4Fac (a : Fin 5) : Fin 4 := if a.val ≤ 1 then 0 else ⟨a.val - 1, by omega⟩

theorem toy4Fac_mono {a b : Fin 5} (h : toy4Fac b < toy4Fac a) : b < a := by
  revert a b; decide

theorem toy4Fac_gen : ∀ e : Fin 4, toy4Fac ((![1, 2, 3, 4] : Fin 4 → Fin 5) e) = e := by decide

theorem toy4Fac_eq_one : ∀ a : Fin 5, toy4Fac a = 1 → a = 2 := by decide

theorem toy4_zero_ne_gen : ∀ e : Fin 4, (0 : Fin 5) ≠ (![1, 2, 3, 4] : Fin 4 → Fin 5) e := by decide

theorem toy4O_coll : ∀ i j : Fin 3, i < j →
    ¬ (![1, 3, 4, 0] : Fin 4 → Fin 5) j.castSucc ≤ (![1, 3, 4, 0] : Fin 4 → Fin 5) i.castSucc := by
  decide

theorem toy4O_orth : ∀ i : Fin 3, ¬ (![1, 3, 4, 0] : Fin 4 → Fin 5) i.castSucc ≤ 0 := by decide

/-- The toy decomposition with the atom second.

v3: beyond (cf. prop:krz-selection, l. 3500) -/
abbrev toy4 : SelectionData.{0} 3 where
  Obj := Finset (Fin 5)
  zero := ∅
  shift X _ := X
  RHomZero X Y := ∀ a ∈ X, ∀ b ∈ Y, ¬ a ≤ b
  rhom_shift_left _ _ _ := Iff.rfl
  rhom_shift_right _ _ _ := Iff.rfl
  rhom_zero _ := by simp
  rhom_self X h := by
    ext a; simp only [Finset.notMem_empty, iff_false]; intro ha; exact h a ha a ha le_rfl
  InFac X p := ∀ a ∈ X, toy4Fac a = p
  atom := 1
  gen e := {(![1, 2, 3, 4] : Fin 4 → Fin 5) e}
  gen_mem e := by intro a ha; rw [Finset.mem_singleton.mp ha]; exact toy4Fac_gen e
  semiorth := by
    intro X Y p q hX hY hqp a ha b hb hab
    have := toy4Fac_mono (a := a) (b := b) (by rw [hX a ha, hY b hb]; exact hqp)
    exact absurd hab (not_le.mpr this)
  Exceptional X := X.Nonempty ∧ (2 : Fin 5) ∉ X
  atom_no_exc := by
    rintro X ⟨⟨a, ha⟩, h2⟩ hX
    exact h2 (toy4Fac_eq_one a (hX a ha) ▸ ha)
  Stable X := X = {1} ∨ X = {2} ∨ X = {3} ∨ X = {4}
  stable_ne X h := by rcases h with rfl | rfl | rfl | rfl <;> simp
  exc_stable := by
    intro X e he hX hXe
    refine ⟨0, ?_⟩
    rcases hX with rfl | rfl | rfl | rfl <;>
    · have := hXe _ (Finset.mem_singleton_self _)
      subst this
      first | exact absurd rfl he | decide
  sel X h := by
    rcases h with rfl | rfl | rfl | rfl <;>
      exact ⟨_, fun a ha ↦ by rw [Finset.mem_singleton.mp ha]⟩

/-- Points of `toy4`: one skyscraper, `univ`. -/
def toy4Points : toy4.Points where
  Pt := Unit
  sky _ := Finset.univ
  sky_ne_shift _ e _ _ := by
    intro h
    have h' : (Finset.univ : Finset (Fin 5)) = {(![1, 2, 3, 4] : Fin 4 → Fin 5) e} := h
    have h0 : (0 : Fin 5) ∈ ({(![1, 2, 3, 4] : Fin 4 → Fin 5) e} : Finset (Fin 5)) :=
      h' ▸ Finset.mem_univ _
    rw [Finset.mem_singleton] at h0
    exact toy4_zero_ne_gen e h0
  serre X _ h := by
    intro a ha b _
    exact absurd le_rfl (h a (Finset.mem_univ a) a ha)
  spanning X h := by
    ext a; simp only [Finset.notMem_empty, iff_false]; intro ha
    exact h () a ha a (Finset.mem_univ a) le_rfl

/-- `O(j)` in `toy4`: `{1}`, `{3}`, `{4}`, `{0}`. -/
def toy4O (j : Fin 4) : Finset (Fin 5) := {(![1, 3, 4, 0] : Fin 4 → Fin 5) j}

/-- The index `j` of `O(j)` (for `ch O(j) = e^{jh}`). -/
def toy4Idx (X : Finset (Fin 5)) : ℕ :=
  if X = {1} then 0 else if X = {3} then 1 else if X = {4} then 2 else 3

/-- The Kuznetsov data of `toy4`. -/
def toy4Kuz : toy4.Kuz where
  O := toy4O
  O_exc i := by
    refine ⟨Finset.singleton_nonempty _, ?_⟩
    simp only [toy4O, Finset.mem_singleton]; revert i; decide
  O_hom i j hij := by
    intro h
    apply h _ (Finset.mem_singleton_self _) _ (Finset.mem_singleton_self _)
    revert hij; revert i j; decide
  O_coll i j hij := by
    intro a ha b hb
    rw [Finset.mem_singleton.mp ha, Finset.mem_singleton.mp hb]
    exact toy4O_coll i j hij
  InKu F := F ⊆ {0}
  ku_orth i F hF := by
    intro a ha b hb
    rw [Finset.mem_singleton.mp ha, Finset.mem_singleton.mp (hF hb)]
    exact toy4O_orth i
  StableKu F := F = {0}
  stableKu_mem F hF := hF ▸ subset_rfl
  ku_gen h := by
    have := h {0} rfl 0 (Finset.mem_singleton_self _) 1 (by decide)
    exact absurd (by decide) this
  serre F hF h := by
    intro a _ b hb
    have hb0 : b = 0 := Finset.mem_singleton.mp (hF hb)
    subst hb0
    exact absurd (by decide) (h 0 hb 1 (by decide))
  InSpan := False
  proj_zero h := by
    have := h {0} subset_rfl 0 (by decide) 0 (Finset.mem_singleton_self _)
    exact this le_rfl
  ch X m := ((toy4Idx X : ℕ) : ℚ) ^ m / m.factorial
  ch_span h := h.elim

/-- **The hypotheses of `krz_selection_fourfold` hold in `toy4`** (atom second).

v3: beyond (cf. prop:krz-selection, l. 3500) -/
theorem toy4_hyps : toy4.atom ≠ 0 ∧ (∀ e, e ≠ toy4.atom → toy4.gen e ≠ toy4.zero) ∧
    ∀ (j : Fin 4) m, toy4Kuz.ch (toy4Kuz.O j) m = ((j : ℕ) : ℚ) ^ m / m.factorial := by
  refine ⟨by decide, fun e _ ↦ (Finset.singleton_nonempty _).ne_empty, fun j m ↦ ?_⟩
  have : toy4Idx (toy4O j) = (j : ℕ) := by revert j; decide
  change ((toy4Idx (toy4O j) : ℕ) : ℚ) ^ m / m.factorial = _
  rw [this]

/-- In `toy4`, `σ` has stable objects, and `O, O(1), O(2)` are among them. -/
theorem toy4_O_stable : ∀ i : Fin 3, toy4.Stable (toy4Kuz.O i.castSucc) := by
  intro i
  change toy4O i.castSucc = {1} ∨ toy4O i.castSucc = {2} ∨ toy4O i.castSucc = {3} ∨
    toy4O i.castSucc = {4}
  fin_cases i <;> simp [toy4O]

/-- In `toy4`, the `σ|_𝒜`-stable object `{0}` is not `σ`-stable. -/
theorem toy4_ku_not_stable : toy4Kuz.StableKu {0} ∧ ¬ toy4.Stable {0} := by
  refine ⟨rfl, ?_⟩
  rintro (h | h | h | h) <;> simp [Finset.ext_iff] at h

/-! ### Non-vacuity of `KuzGlued`: a glued condition (atom first)

`KuzGlued` is satisfiable. Take one exceptional object (`k = 1`), objects the multiplicity vectors
of `Gluing.toyHeart` (`Fin 2 → ℕ`), factor `0` the atom `⟨S_0⟩` and factor `1` the exceptional
factor `⟨S_1⟩`, `σ`-stability the stability of the glued heart `Gluing.toyHeart`, and the
Kuznetsov ordering `⟨𝒜, O⟩ = ⟨⟨S_0⟩, ⟨S_1⟩⟩`. Then `σ` is glued from the Kuznetsov ordering
(`toy1_kuzGlued`). The atom is first here, as `not_kuzGlued` requires. -/

open Gluing in
/-- The toy decomposition with one exceptional factor, the atom first. -/
abbrev toy1 : SelectionData.{0} 1 where
  Obj := Fin 2 → ℕ
  zero := 0
  shift X _ := X
  RHomZero X Y := ∀ a b, X a ≠ 0 → Y b ≠ 0 → ¬ a ≤ b
  rhom_shift_left _ _ _ := Iff.rfl
  rhom_shift_right _ _ _ := Iff.rfl
  rhom_zero _ := by intro a b h; exact absurd rfl h
  rhom_self X h := by funext a; by_contra ha; exact h a a ha ha le_rfl
  InFac X p := toyHeart.mem X p
  atom := 0
  gen e := e2 e 1
  gen_mem e := fun j hj ↦ e2_ne _ hj
  semiorth := by
    intro X Y p q hX hY hqp a b ha hb hab
    have hap : a = p := by by_contra h; exact ha (hX a h)
    have hbq : b = q := by by_contra h; exact hb (hY b h)
    subst hap hbq
    exact absurd hab (not_le.mpr hqp)
  Exceptional X := X ≠ 0 ∧ X 0 = 0
  atom_no_exc := by
    rintro X ⟨hX, hX0⟩ hm
    apply hX; funext j
    by_cases hj : j = 0
    · subst hj; exact hX0
    · exact hm j hj
  Stable := toyHeart.StableA
  stable_ne _ h := h.2.1
  exc_stable := by
    intro X e he hX hXe
    have he1 : e = 1 := by fin_cases e <;> simp_all
    subst he1
    refine ⟨0, ?_⟩
    have hX0 : X 0 = 0 := hXe 0 (by decide)
    have hX1 : X 1 ≠ 0 := by
      intro h; apply hX.2.1; change X = (0 : Fin 2 → ℕ); funext j; fin_cases j <;> simp_all
    have hle : X 1 ≤ 1 := by
      by_contra hlt
      have hS : toyHeart.mem (e2 1 1) 1 := fun j hj ↦ e2_ne _ hj
      have := hX.2.2 (e2 1 1) (GluedHeart.InHeart.base hS) (by
          intro l; fin_cases l
          · change e2 1 1 0 ≤ X 0; simp [e2_ne _ (show (0 : Fin 2) ≠ 1 by decide)]
          · change e2 1 1 1 ≤ X 1; simp; omega)
        (fun h ↦ by have h' : e2 1 1 1 = (0 : Fin 2 → ℕ) 1 := congrFun h 1; simp at h')
        (fun h ↦ by have h' : e2 1 1 1 = X 1 := congrFun h 1; simp at h'; omega)
      exact lt_irrefl _ this
    funext j; fin_cases j
    · change X 0 = e2 1 1 0; simp [hX0, e2_ne _ (show (0 : Fin 2) ≠ 1 by decide)]
    · change X 1 = e2 1 1 1; simp; omega
  sel _ h := toyHeart.orth_sectorial toyHeart_orthHyp h

open Gluing in
/-- The Kuznetsov ordering `⟨⟨S_0⟩, ⟨S_1⟩⟩` of `toy1`: `O = S_1`. -/
def toy1Kuz : toy1.Kuz where
  O _ := e2 1 1
  O_exc _ := ⟨fun h ↦ by have := congrFun h 1; simp at this, e2_ne _ (by decide)⟩
  O_hom i j hij := absurd hij (by omega)
  O_coll i j hij := absurd hij (by omega)
  InKu F := toyHeart.mem F 0
  ku_orth _ F hF := by
    intro a b ha hb hab
    have ha1 : a = 1 := by by_contra h; exact ha (e2_ne _ h)
    have hb0 : b = 0 := by by_contra h; exact hb (hF b h)
    subst ha1 hb0; exact absurd hab (by decide)
  StableKu F := F = e2 0 1
  stableKu_mem F hF := hF ▸ fun j hj ↦ e2_ne _ hj
  ku_gen h := by
    exfalso
    exact h (e2 0 1) rfl 0 1 (by simp) (by simp) (by decide)
  serre F hF h := by
    intro a b _ hb
    have hb0 : b = 0 := by by_contra hb'; exact hb (hF b hb')
    subst hb0
    exact absurd (by decide) (h 0 1 hb (by simp))
  InSpan := True
  proj_zero _ := trivial
  ch _ _ := 0
  ch_span _ := ⟨0, fun _ ↦ by simp⟩

open Gluing in
/-- **`KuzGlued` is satisfiable**: in `toy1`, `σ` is glued from the Kuznetsov ordering.

v3: beyond (cf. prop:krz-selection, l. 3500) -/
theorem toy1_kuzGlued : toy1.KuzGlued toy1Kuz :=
  ⟨{ M := toyHeart
     P := toyHeartProj
     emb := id
     stable_of_heart := fun _ _ h ↦ h
     stableKu_heart := fun F hF ↦ ⟨e2 0 1, 0, toyHeart_stableI_single 0, hF⟩
     O_simple := fun i ↦ ⟨e2 1 1, 0, by rw [Fin.fin_one_eq_zero i]; exact toyHeart_stableI_single 1,
       rfl⟩ }⟩

/-! ### Prop. `prop:krz-selection` for the cubic fourfold and threefold -/

/-- **Prop. `prop:krz-selection`, cubic fourfold.** Three exceptional factors and the atom
`𝒟_atom ≃ 𝒜_X` not first; `σ` in the selection region. Then `σ` is not geometric, and it is not
glued from `⟨𝒜_X, O, O(1), O(2)⟩` (given `ch O(m) = e^{mh}`).

v3: prop:krz-selection, l. 3500 -/
theorem krz_selection_fourfold (D : SelectionData.{u} 3) (hatom : D.atom ≠ 0)
    (hgen : ∀ e, e ≠ D.atom → D.gen e ≠ D.zero) (P : D.Points) (K : D.Kuz)
    (hch : ∀ (j : Fin 4) m, K.ch (K.O j) m = ((j : ℕ) : ℚ) ^ m / m.factorial) :
    ¬ D.Geometric P ∧ ¬ D.KuzGluedConseq K ∧ ¬ D.KuzGlued K := by
  suffices hch : ¬ ∃ c : Fin _ → ℚ, ∀ m,
      K.ch (K.O (Fin.last _)) m = ∑ i, c i * K.ch (K.O i.castSucc) m from
    ⟨D.not_geometric P hatom.symm (hgen 0 hatom.symm), D.not_kuzGluedConseq K hatom hch,
      D.not_kuzGlued K hatom hch⟩
  rintro ⟨c, hc⟩
  apply ch_O3_not_mem_span (fun j m ↦ (j : ℚ) ^ m / m.factorial) (fun _ _ ↦ rfl)
  refine ⟨c, fun m ↦ ?_⟩
  have := hc m
  simp only [hch, Fin.val_last, Fin.val_castSucc] at this
  simpa using this

/-- **Prop. `prop:krz-selection`, cubic threefold.** Two exceptional factors and the atom
`𝒟_atom ≃ Ku(Y)` not first; `σ` in the selection region. Then `σ` is not geometric, and it is not
glued from `⟨Ku(Y), O, O(1)⟩` (given `ch O(m) = e^{mh}`).

v3: prop:krz-selection, l. 3500 -/
theorem krz_selection_threefold (D : SelectionData.{u} 2) (hatom : D.atom ≠ 0)
    (hgen : ∀ e, e ≠ D.atom → D.gen e ≠ D.zero) (P : D.Points) (K : D.Kuz)
    (hch : ∀ (j : Fin 3) m, K.ch (K.O j) m = ((j : ℕ) : ℚ) ^ m / m.factorial) :
    ¬ D.Geometric P ∧ ¬ D.KuzGluedConseq K ∧ ¬ D.KuzGlued K := by
  suffices hch : ¬ ∃ c : Fin _ → ℚ, ∀ m,
      K.ch (K.O (Fin.last _)) m = ∑ i, c i * K.ch (K.O i.castSucc) m from
    ⟨D.not_geometric P hatom.symm (hgen 0 hatom.symm), D.not_kuzGluedConseq K hatom hch,
      D.not_kuzGlued K hatom hch⟩
  rintro ⟨c, hc⟩
  apply ch_O2_not_mem_span (fun j m ↦ (j : ℚ) ^ m / m.factorial) (fun _ _ ↦ rfl)
  refine ⟨c, fun m ↦ ?_⟩
  have := hc m
  simp only [hch, Fin.val_last, Fin.val_castSucc] at this
  simpa using this

/-- **`Ku(Y)` contains no exceptional object**, the input `SelectionData.atom_no_exc` for the
threefold: if every object of `Ku(Y)` has its class in `K(Ku(Y))_amb` (orthogonal to `O`, `O(1)`)
and an exceptional object has `χ(E, E) = 1`, then no exceptional object lies in `Ku(Y)`.

v3: l. 3554–3557 -/
theorem atom_no_exc_threefold {Obj : Type*} (InKu Exceptional : Obj → Prop)
    (cl : Obj → ℚ × ℚ × ℚ × ℚ)
    (hcl : ∀ E, InKu E → chi (chO 0) (cls (cl E).1 (cl E).2.1 (cl E).2.2.1 (cl E).2.2.2) = 0 ∧
      chi (chO 1) (cls (cl E).1 (cl E).2.1 (cl E).2.2.1 (cl E).2.2.2) = 0)
    (hexc : ∀ E, Exceptional E →
      chi (cls (cl E).1 (cl E).2.1 (cl E).2.2.1 (cl E).2.2.2)
        (cls (cl E).1 (cl E).2.1 (cl E).2.2.1 (cl E).2.2.2) = 1) :
    ∀ E, Exceptional E → ¬ InKu E := fun E he hk ↦
  ku_no_exceptional_class _ _ _ _ (hcl E hk).1 (hcl E hk).2 (hexc E he)

/-- **Prop. `prop:krz-selection` in `toy4`**: its conclusion, for a decomposition with the atom
second and a `σ` with stable objects.

v3: beyond (cf. prop:krz-selection, l. 3500) -/
theorem toy4_krz_selection :
    ¬ toy4.Geometric toy4Points ∧ ¬ toy4.KuzGluedConseq toy4Kuz ∧ ¬ toy4.KuzGlued toy4Kuz :=
  krz_selection_fourfold toy4 toy4_hyps.1 toy4_hyps.2.1 toy4Points toy4Kuz toy4_hyps.2.2

end K3Atoms.KrzSelection
