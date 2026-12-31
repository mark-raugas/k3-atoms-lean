module

public import Mathlib
public import K3Atoms.P1Classes

/-!
# The Künneth tables of `ℙ¹ × ℙ¹` (App. `app:kunneth`)

Supports, in arXiv:2608.12191 (v3), App. `app:kunneth` (v3: app:kunneth, l. 6513) and Lemma
`lem:ext` (v3: lem:ext, l. 1763) ("in tabulated form").

## Main definitions

* `h0`, `h1`: the cohomology dimensions `h⁰(𝒪(n)) = max(n + 1, 0)`,
  `h¹(𝒪(n)) = max(−n − 1, 0)` on `ℙ¹`;
* `rhom`: the dimension vector of `RHom(𝒪(a,b), 𝒪(c,d))` in degrees `0, 1, 2`.

## Main results

* `rhom_O_neg_one_left`, `rhom_O_neg_one_right`: a factor `𝒪(−1)` in either slot gives `RHom = 0`;
* the twelve rows of the table (`table_*`);
* `rhom_collection`: on the collection `𝒪, 𝒪(1,0), 𝒪(0,1), 𝒪(1,1)` every `RHom` is either
  concentrated in degree `0` with dimension `(c − a + 1)(d − b + 1)` (forward, `a ≤ c`, `b ≤ d`)
  or zero; so the collection is strong exceptional and `𝒪(1,0)`, `𝒪(0,1)` are completely
  orthogonal (`orthogonal_middle`);
* `collection_K0_basis`: the classes of the collection are a `ℤ`-basis of the Chern-character
  lattice `ℤ⁴` of `P1Classes` (the K-theoretic shadow of fullness).

## Implementation notes

The input is the classical cohomology of line bundles on `ℙ¹` and the Künneth formula
`RHom(𝒪(a,b), 𝒪(c,d)) = H^•(𝒪(c − a)) ⊗ H^•(𝒪(d − b))`, encoded as a dimension vector. Sheaf
cohomology itself is not formalised (not in Mathlib); these two facts enter as the definitions.
Fullness itself, generation of `D^b(ℙ¹ × ℙ¹)`, is not formalised: Mathlib has no derived category
of coherent sheaves.

## References

* arXiv:2608.12191 (v3), App. `app:kunneth`, Lemma `lem:ext`
-/

@[expose] public section

namespace K3Atoms.KunnethTables

/-- `h⁰(ℙ¹, 𝒪(n)) = max(n + 1, 0)`. -/
def h0 (n : ℤ) : ℕ := (n + 1).toNat

/-- `h¹(ℙ¹, 𝒪(n)) = max(−n − 1, 0)`. -/
def h1 (n : ℤ) : ℕ := (-n - 1).toNat

/-- Dimensions of `RHom(𝒪(a,b), 𝒪(c,d))` in degrees `0, 1, 2` (Künneth).

v3: app:kunneth, l. 6513; l. 6515–6518 -/
def rhom (a b c d : ℤ) : ℕ × ℕ × ℕ :=
  (h0 (c - a) * h0 (d - b),
   h0 (c - a) * h1 (d - b) + h1 (c - a) * h0 (d - b),
   h1 (c - a) * h1 (d - b))

theorem h0_neg_one : h0 (-1) = 0 := rfl
theorem h1_neg_one : h1 (-1) = 0 := rfl

/-- `H^•(ℙ¹, 𝒪(−1)) = 0` in the first slot kills `RHom`.

v3: l. 6545–6546; l. 1788–1790 -/
theorem rhom_O_neg_one_left (a b c d : ℤ) (h : c - a = -1) : rhom a b c d = (0, 0, 0) := by
  simp [rhom, h, h0_neg_one, h1_neg_one]

/-- `H^•(ℙ¹, 𝒪(−1)) = 0` in the second slot kills `RHom`.

v3: l. 6545–6546; l. 1788–1790 -/
theorem rhom_O_neg_one_right (a b c d : ℤ) (h : d - b = -1) : rhom a b c d = (0, 0, 0) := by
  simp [rhom, h, h0_neg_one, h1_neg_one]

/-! ### The rows of the table -/

/-- Table row `𝒪 → 𝒪(1,0)`.

v3: l. 6527–6528 -/
theorem table_O_O10 : rhom 0 0 1 0 = (2, 0, 0) := by decide
/-- Table row `𝒪 → 𝒪(0,1)`.

v3: l. 6527–6528 -/
theorem table_O_O01 : rhom 0 0 0 1 = (2, 0, 0) := by decide
/-- Table row `𝒪(1,0) → 𝒪(1,1)`.

v3: l. 6529–6531 -/
theorem table_O10_O11 : rhom 1 0 1 1 = (2, 0, 0) := by decide
/-- Table row `𝒪(0,1) → 𝒪(1,1)`.

v3: l. 6529–6531 -/
theorem table_O01_O11 : rhom 0 1 1 1 = (2, 0, 0) := by decide
/-- Table row `𝒪 → 𝒪(1,1)`.

v3: l. 6532–6533 -/
theorem table_O_O11 : rhom 0 0 1 1 = (4, 0, 0) := by decide
/-- Table row `𝒪(1,0) → 𝒪(0,1)`.

v3: l. 6534–6535 -/
theorem table_O10_O01 : rhom 1 0 0 1 = (0, 0, 0) := by decide
/-- Table row `𝒪(0,1) → 𝒪(1,0)`.

v3: l. 6534–6535 -/
theorem table_O01_O10 : rhom 0 1 1 0 = (0, 0, 0) := by decide
/-- Table row `𝒪(1,0) → 𝒪`.

v3: l. 6536–6537 -/
theorem table_O10_O : rhom 1 0 0 0 = (0, 0, 0) := by decide
/-- Table row `𝒪(0,1) → 𝒪`.

v3: l. 6536–6537 -/
theorem table_O01_O : rhom 0 1 0 0 = (0, 0, 0) := by decide
/-- Table row `𝒪(1,1) → 𝒪(1,0)`.

v3: l. 6538–6540 -/
theorem table_O11_O10 : rhom 1 1 1 0 = (0, 0, 0) := by decide
/-- Table row `𝒪(1,1) → 𝒪(0,1)`.

v3: l. 6538–6540 -/
theorem table_O11_O01 : rhom 1 1 0 1 = (0, 0, 0) := by decide
/-- Table row `𝒪(1,1) → 𝒪`.

v3: l. 6541 -/
theorem table_O11_O : rhom 1 1 0 0 = (0, 0, 0) := by decide

/-- **The collection `𝒪, 𝒪(1,0), 𝒪(0,1), 𝒪(1,1)` is strong exceptional** (Lemma `lem:ext`):
for `a, b, c, d ∈ {0, 1}`, `RHom(𝒪(a,b), 𝒪(c,d))` is concentrated in degree `0` with dimension
`(c − a + 1)(d − b + 1)` if `a ≤ c` and `b ≤ d`, and is zero otherwise.

v3-note: Strong exceptional only. Fullness (generation of `D^b(ℙ¹ × ℙ¹)`) is not formalised:
Mathlib has no bounded derived category of coherent sheaves and no Beilinson resolution, and an
abstract model with generation as a field would assume the claim. Its K-theoretic consequence
(the four classes are a `ℤ`-basis of the Chern-character lattice) is `collection_K0_basis`.

v3: lem:ext, l. 1763 -/
theorem rhom_collection (a b c d : Fin 2) :
    rhom a b c d = if a ≤ c ∧ b ≤ d then
      (((c : ℤ) - a + 1).toNat * ((d : ℤ) - b + 1).toNat, 0, 0) else (0, 0, 0) := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> decide

/-- Every backward or orthogonal pair of the collection has a factor `𝒪(−1)`.

v3: l. 6545–6546; l. 1788–1790 -/
theorem backward_has_neg_one (a b c d : Fin 2) (h : ¬ (a ≤ c ∧ b ≤ d)) :
    ((c : ℤ) - a = -1 ∨ (d : ℤ) - b = -1) := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> simp_all

/-- `B = ⟨𝒪(1,0)⟩ ⊕ ⟨𝒪(0,1)⟩` is a completely orthogonal pair.

v3: lem:ext, l. 1763; l. 6547–6549 -/
theorem orthogonal_middle : rhom 1 0 0 1 = (0, 0, 0) ∧ rhom 0 1 1 0 = (0, 0, 0) :=
  ⟨table_O10_O01, table_O01_O10⟩

/-! ### The K-theoretic shadow of fullness -/

open K3Atoms.P1Classes in
/-- **The classes of the collection span the Chern-character lattice** (a consequence of the
fullness asserted in Lemma `lem:ext`, not fullness itself): in the coordinates
`(rk, c₁·h₂, c₁·h₁, ch₂)` of `P1Classes.chO2`, every line bundle has
`[𝒪(p,q)] = (1−p)(1−q)[𝒪] + p(1−q)[𝒪(1,0)] + (1−p)q[𝒪(0,1)] + pq[𝒪(1,1)]`, and every
`v ∈ ℤ⁴` is a unique integer combination of the four classes (the classes are a `ℤ`-basis).

v3-note: K-theoretic consequence only: fullness (the four objects generate `D^b(ℙ¹ × ℙ¹)` as a
triangulated category) is not formalised; `K₀(ℙ¹ × ℙ¹) ≅ ℤ⁴` via these coordinates is the
classical input of `P1Classes`.

v3: beyond (cf. lem:ext, l. 1763) -/
theorem collection_K0_basis :
    (∀ p q : ℤ, chO2 p q = ((1 - p) * (1 - q)) • chO2 0 0 + (p * (1 - q)) • chO2 1 0
      + ((1 - p) * q) • chO2 0 1 + (p * q) • chO2 1 1) ∧
    ∀ v : ℤ × ℤ × ℤ × ℤ, ∃! c : Fin 4 → ℤ,
      v = c 0 • chO2 0 0 + c 1 • chO2 1 0 + c 2 • chO2 0 1 + c 3 • chO2 1 1 := by
  refine ⟨fun p q ↦ ?_, fun ⟨r, a, b, k⟩ ↦ ?_⟩
  · simp only [chO2, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, Prod.mk.injEq]
    refine ⟨by ring, by ring, by ring, by ring⟩
  · refine ⟨![r - a - b + k, a - k, b - k, k], ?_, fun c hc ↦ ?_⟩
    · simp only [chO2, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, Prod.mk.injEq]
      simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
      refine ⟨by ring, by ring, by ring, by ring⟩
    · simp only [chO2, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, Prod.mk.injEq] at hc
      obtain ⟨h1, h2, h3, h4⟩ := hc
      funext i
      fin_cases i <;> simp <;> linarith

end K3Atoms.KunnethTables
