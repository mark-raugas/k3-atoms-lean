module

public import Mathlib
public import K3Atoms.NaturalSOD

/-!
# Consistency of the hypotheses of `NaturalSOD` (Prop. `prop:natural-sod`(2))

`NaturalSOD.natural_sod_two` is proved from two hypothesis structures, `FourfoldData` and
`SectorData D θ`. This file shows that they are jointly satisfiable, by an honest numerical model,
so the theorem is not vacuous (v3: beyond (cf. prop:natural-sod, l. 2624)).

## Main definitions

* `FourfoldData.model`: the numerical model. Objects are formal `ℤ`-combinations of the
  generators `O(k)` and `O_L(k)` (`L ⊂ X` a line), i.e. classes in the sublattice of `K₀(X)` they
  span (`KObj`);
* `chiB`: the Euler pairing `χ` of the model;
* `canonicalSectors`: for any `D : FourfoldData` and `0 < θ < π/6`, the sectors
  `𝒜₀ = ker L`, `𝒜₉ = ℂ Γ̂ChO`, `𝒜_{9ζ₃²} = ℂ Γ̂ChO(1)`, `𝒜_{9ζ₃} = ℂ Γ̂ChO(−1)`, all
  others `0`; the orthogonality follows from `χ(O, O(−1)) = χ(O(1), O(−1)) = χ(O(1), O) = 0` and
  the definition of `L`.

## Main results

* `natural_sod_two_consistent`: the hypotheses of `natural_sod_two` are satisfiable, with a
  nonzero `Γ̂Ch E`, `E ∈ Ku(X)`, in `𝒜₀(θ)`. No hypothesis of either structure needed changing.

## Implementation notes

In `FourfoldData.model`:

* `ch` is the ambient Chern character, `ch O(k) = e^{kh}` (`chO4`) and
  `ch O_L(k) = h³/3 + ((2k − 1)/6) h⁴` (`chOL`, forced by `χ(O, O_L(k)) = k + 1`,
  `CubicKTheory.chOL_spec`).
* `χ` is the true Euler pairing: it is defined over `ℤ` on generators (`χ(O(j), O(k)) =
  (n + 1)(n + 2)(n² + 3n + 4)/8` with `n = k − j`, `χ(O(j), O_L(k)) = k − j + 1`,
  `χ(O_L(j), O(k)) = j − k − 2`, `χ(O_L(j), O_L(k)) = 0`) and extended bilinearly, and
  `chi_cast` shows it equals the Hirzebruch–Riemann–Roch integral `chi4 (ch E) (ch F)` (with the
  Todd class `todd4`) for all objects.
* Twisting by `O(k)` shifts the generators; Serre duality and twist invariance hold on
  generators and hence everywhere.
* `Ku(X)` is the numerical Kuznetsov lattice `{E | χ(O(k), E) = 0, k = 0, 1, 2}`; it contains the
  classes `λ₁, λ₂` of `CubicKTheory` (`ku_lam1`, `ku_lam2`), with `ch` equal to
  `CubicKTheory.lam1`, `lam2`.
* `gch E := (ch E, 0)`: the Chern character itself, **not** twisted by the Gamma class `Γ̂_X`
  (whose coefficients involve `ζ(3)`; the hypotheses only see the induced pairing), and
  `pair` is the HRR form `∫_X a^∨ b td_X` on the ambient part plus the dot product on the
  primitive part (any form orthogonal to the ambient part would do). So `hrr` is HRR itself.

## References

* arXiv:2608.12191 (v3), Prop. `prop:natural-sod`
-/

@[expose] public section

namespace K3Atoms.NaturalSOD

open Module Complex Finset K3Atoms.CubicKTheory KrzSelection

/-! ### HRR on the fourfold is bilinear -/

/-- `chi4` in coordinates (any `a, b : ℕ → ℚ`; only the coefficients of `1, …, h⁴` enter).

v3: beyond (cf. prop:natural-sod, l. 2624) -/
theorem chi4_expand (a b : ℕ → ℚ) :
    chi4 a b = a 0 * (b 0 + 9 * b 1 / 4 + 15 * b 2 / 4 + 9 * b 3 / 2 + 3 * b 4)
        + a 1 * (-9 * b 0 / 4 - 15 * b 1 / 4 - 9 * b 2 / 2 - 3 * b 3)
        + a 2 * (15 * b 0 / 4 + 9 * b 1 / 2 + 3 * b 2) + a 3 * (-9 * b 0 / 2 - 3 * b 1)
        + 3 * a 4 * b 0 := by
  simp only [chi4, tmul, sum_range_succ, sum_range_zero, dual, todd4]
  norm_num [cls5]
  ring

theorem chi4_zero_left (b : ℕ → ℚ) : chi4 0 b = 0 := by rw [chi4_expand]; simp

theorem chi4_zero_right (a : ℕ → ℚ) : chi4 a 0 = 0 := by rw [chi4_expand]; simp

theorem chi4_add_left (a a' b : ℕ → ℚ) : chi4 (a + a') b = chi4 a b + chi4 a' b := by
  simp only [chi4_expand, Pi.add_apply]; ring

theorem chi4_add_right (a b b' : ℕ → ℚ) : chi4 a (b + b') = chi4 a b + chi4 a b' := by
  simp only [chi4_expand, Pi.add_apply]; ring

theorem chi4_zsmul_left (n : ℤ) (a b : ℕ → ℚ) : chi4 (n • a) b = n * chi4 a b := by
  simp only [chi4_expand]; simp only [Pi.smul_apply]; simp only [zsmul_eq_mul]; ring

theorem chi4_zsmul_right (n : ℤ) (a b : ℕ → ℚ) : chi4 a (n • b) = n * chi4 a b := by
  simp only [chi4_expand]; simp only [Pi.smul_apply]; simp only [zsmul_eq_mul]; ring

namespace Model

/-! ### The numerical model -/

/-- Generators: `Sum.inl k` is `O(k)`, `Sum.inr k` is `O_L(k)`.

v3: beyond (cf. prop:natural-sod, l. 2624) -/
abbrev Gen : Type := ℤ ⊕ ℤ

/-- Objects of the model: formal `ℤ`-combinations of the generators (classes in `K₀(X)`). -/
abbrev KObj : Type := Gen →₀ ℤ

/-- `ch` of the generators. -/
def chG : Gen → ℕ → ℚ
  | .inl k => chO4 k
  | .inr k => chOL k

/-- The ambient Chern character of an object.

v3: beyond (cf. prop:natural-sod, l. 2624) -/
noncomputable def ch : KObj →ₗ[ℤ] (ℕ → ℚ) := Finsupp.linearCombination ℤ chG

theorem ch_single (g : Gen) (a : ℤ) : ch (Finsupp.single g a) = a • chG g := by
  simp [ch, Finsupp.linearCombination_single]

/-- `χ(O(n)) = (n + 1)(n + 2)(n² + 3n + 4)/8` on the cubic fourfold (an integer). -/
def pO (n : ℤ) : ℤ := (n + 1) * (n + 2) * (n ^ 2 + 3 * n + 4) / 8

theorem eight_dvd (n : ℤ) : (8 : ℤ) ∣ (n + 1) * (n + 2) * (n ^ 2 + 3 * n + 4) := by
  obtain ⟨t, ht⟩ := Int.even_mul_succ_self (n + 1)
  obtain ⟨s, hs⟩ := Int.even_mul_succ_self t
  exact ⟨s, by linear_combination ((n + 1) * (n + 1 + 1) + 2 * t + 2) * ht + 4 * hs⟩

theorem pO_cast (n : ℤ) : (pO n : ℚ) = (n + 1) * (n + 2) * (n ^ 2 + 3 * n + 4) / 8 := by
  rw [pO, Int.cast_div (eight_dvd n) (by norm_num)]; push_cast; ring

/-- `χ(O(n)) = χ(O(−3 − n))` (Serre duality, `ω_X = O(−3)`). -/
theorem pO_symm (n : ℤ) : pO (-3 - n) = pO n := by
  unfold pO; congr 1; ring

/-- The Euler pairing on generators.

v3: beyond (cf. prop:natural-sod, l. 2624) -/
def chiGen : Gen → Gen → ℤ
  | .inl j, .inl k => pO (k - j)
  | .inl j, .inr k => k - j + 1
  | .inr j, .inl k => j - k - 2
  | .inr _, .inr _ => 0

/-- **The generator values are the HRR integrals.**

v3: beyond (cf. prop:natural-sod, l. 2624) -/
theorem chiGen_cast (g g' : Gen) : (chiGen g g' : ℚ) = chi4 (chG g) (chG g') := by
  rcases g with j | j <;> rcases g' with k | k <;>
    simp only [chiGen, chG, chO4, chOL, chi4_cls, pO_cast] <;> push_cast <;> ring

/-- The Euler pairing `χ(E, F)` of the model, the bilinear extension of `chiGen`.

v3: beyond (cf. prop:natural-sod, l. 2624) -/
noncomputable def chiB : KObj →ₗ[ℤ] KObj →ₗ[ℤ] ℤ :=
  Finsupp.linearCombination ℤ fun g ↦ Finsupp.linearCombination ℤ (chiGen g)

theorem chiB_single (g g' : Gen) (a b : ℤ) :
    chiB (Finsupp.single g a) (Finsupp.single g' b) = a * b * chiGen g g' := by
  simp [chiB, Finsupp.linearCombination_single]; ring

/-- **`χ` is Hirzebruch–Riemann–Roch:** `χ(E, F) = ∫_X ch(E)^∨ ch(F) td_X` for all objects.

v3: beyond (cf. prop:natural-sod, l. 2624) -/
theorem chi_cast (E F : KObj) : (chiB E F : ℚ) = chi4 (ch E) (ch F) := by
  induction E using Finsupp.induction_linear with
  | zero => simp [chi4_zero_left]
  | add E₁ E₂ h₁ h₂ => simp only [map_add, LinearMap.add_apply, Int.cast_add, h₁, h₂, chi4_add_left]
  | single g a =>
    induction F using Finsupp.induction_linear with
    | zero => simp [chi4_zero_right]
    | add F₁ F₂ h₁ h₂ => simp only [map_add, Int.cast_add, h₁, h₂, chi4_add_right]
    | single g' b =>
      rw [chiB_single, ch_single, ch_single, chi4_zsmul_left, chi4_zsmul_right, ← chiGen_cast]
      push_cast; ring

/-- Twisting the generators by `O(k)`. -/
def twG (k : ℤ) : Gen → Gen := Sum.map (· + k) (· + k)

/-- Twisting by `O(k)`. -/
noncomputable def twL (k : ℤ) : KObj →ₗ[ℤ] KObj := Finsupp.lmapDomain ℤ ℤ (twG k)

theorem twL_single (k : ℤ) (g : Gen) (a : ℤ) :
    twL k (Finsupp.single g a) = Finsupp.single (twG k g) a := by
  simp [twL]

theorem chiGen_tw (k : ℤ) (g g' : Gen) : chiGen (twG k g) (twG k g') = chiGen g g' := by
  rcases g with j | j <;> rcases g' with l | l <;>
    simp only [twG, Sum.map_inl, Sum.map_inr, chiGen] <;> ring_nf

theorem chiGen_serre (g g' : Gen) : chiGen g g' = chiGen g' (twG (-3) g) := by
  rcases g with j | j <;> rcases g' with k | k <;>
    simp only [twG, Sum.map_inl, Sum.map_inr, chiGen]
  · rw [show j + -3 - k = -3 - (k - j) by ring, pO_symm]
  all_goals ring

theorem twG_comp (k l : ℤ) : twG k ∘ twG l = twG (k + l) := by
  funext g; rcases g with j | j <;> simp [twG] <;> ring

theorem twG_zero : twG 0 = id := by
  funext g; rcases g with j | j <;> simp [twG]

theorem chiB_tw (k : ℤ) (E F : KObj) : chiB (twL k E) (twL k F) = chiB E F := by
  induction E using Finsupp.induction_linear with
  | zero => simp
  | add E₁ E₂ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂]
  | single g a =>
    induction F using Finsupp.induction_linear with
    | zero => simp
    | add F₁ F₂ h₁ h₂ => simp only [map_add, h₁, h₂]
    | single g' b => rw [twL_single, twL_single, chiB_single, chiB_single, chiGen_tw]

theorem chiB_serre (E F : KObj) : chiB E F = chiB F (twL (-3) E) := by
  induction E using Finsupp.induction_linear with
  | zero => simp
  | add E₁ E₂ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂]
  | single g a =>
    induction F using Finsupp.induction_linear with
    | zero => simp
    | add F₁ F₂ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂]
    | single g' b => rw [twL_single, chiB_single, chiB_single, chiGen_serre]; ring

/-- The ambient HRR form `∫_X a^∨ b td_X` (coefficients as in `CubicKTheory.chi4_cls`). -/
noncomputable def ambC (a b : Fin 5 → ℂ) : ℂ :=
  a 0 * (b 0 + 9 * b 1 / 4 + 15 * b 2 / 4 + 9 * b 3 / 2 + 3 * b 4)
    + a 1 * (-9 * b 0 / 4 - 15 * b 1 / 4 - 9 * b 2 / 2 - 3 * b 3)
    + a 2 * (15 * b 0 / 4 + 9 * b 1 / 2 + 3 * b 2) + a 3 * (-9 * b 0 / 2 - 3 * b 1)
    + 3 * a 4 * b 0

/-- The pairing of the model: `ambC` on ambient classes, the dot product on primitive classes,
ambient ⟂ primitive.

v3: beyond (cf. prop:natural-sod, l. 2624) -/
noncomputable def pairC : Coh →ₗ[ℂ] Coh →ₗ[ℂ] ℂ :=
  LinearMap.mk₂ ℂ (fun v w ↦ ambC v.1 w.1 + v.2 ⬝ᵥ w.2)
    (by intros; simp only [ambC, Prod.fst_add, Prod.snd_add, Pi.add_apply, add_dotProduct]; ring)
    (by intros; simp only [ambC, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul,
      smul_dotProduct]; ring)
    (by intros; simp only [ambC, Prod.fst_add, Prod.snd_add, Pi.add_apply, dotProduct_add]; ring)
    (by intros; simp only [ambC, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul,
      dotProduct_smul]; ring)

theorem pairC_apply (v w : Coh) : pairC v w = ambC v.1 w.1 + v.2 ⬝ᵥ w.2 := rfl

/-- `gch E := (ch E, 0)` (no Gamma-class twist; see the module docstring). -/
noncomputable def gchM (E : KObj) : Coh := (fun i ↦ ((ch E i : ℚ) : ℂ), 0)

/-- The numerical Kuznetsov lattice `⟨O, O(1), O(2)⟩^⊥`. -/
def KuM (E : KObj) : Prop :=
  ∀ k : ℤ, k ∈ ({0, 1, 2} : Finset ℤ) → chiB (Finsupp.single (.inl k) 1) E = 0

end Model

open Model in
/-- **A model of `FourfoldData`:** `ℤ`-combinations of `O(k)`, `O_L(k)` with the true Euler
pairing (HRR with `todd4`), the numerical Kuznetsov lattice, `gch = ch` and the HRR form as
`pair` (see the module docstring).

v3: beyond (cf. prop:natural-sod, l. 2624)
v3-note: `gch` is `ch` without the Gamma class, and `Ku` is the numerical lattice
`⟨O, O(1), O(2)⟩^⊥`; objects are classes, not complexes. -/
noncomputable def FourfoldData.model : FourfoldData where
  Obj := KObj
  O k := Finsupp.single (.inl k) 1
  tw k E := twL k E
  Ku := KuM
  chi E F := chiB E F
  gch := gchM
  pair := pairC
  hrr E F := by
    have h := chi_cast E F
    rw [chi4_expand] at h
    rw [pairC_apply, ← Rat.cast_intCast, h]
    simp [gchM, ambC]
  chi_O j k := by
    rw [chi_cast, ch_single, ch_single, one_smul, one_smul]; rfl
  ku_orth _ hE := hE
  tw_O k j := by simp only [twL_single, twG, Sum.map_inl]
  tw_tw k l E := by
    simp only [twL, Finsupp.lmapDomain_apply, ← Finsupp.mapDomain_comp, twG_comp]
  tw_zero E := by simp [twL, twG_zero]
  chi_tw := chiB_tw
  serre := chiB_serre
  gch_O_amb _ := rfl
  prim_orth a p := by simp [pairC_apply, ambC]

namespace Model

/-- `λ₁ = [O_L(1)] − [O(1)] + 4[O]`. -/
noncomputable def lam1Obj : KObj :=
  Finsupp.single (.inr 1) 1 - Finsupp.single (.inl 1) 1 + 4 • Finsupp.single (.inl 0) 1

/-- `λ₂ = [O_L(2)] − [O(2)] + 4[O(1)] − 6[O]`. -/
noncomputable def lam2Obj : KObj :=
  Finsupp.single (.inr 2) 1 - Finsupp.single (.inl 2) 1 + 4 • Finsupp.single (.inl 1) 1
    - 6 • Finsupp.single (.inl 0) 1

/-- `ch λ₁` is `CubicKTheory.lam1`.

v3: beyond (cf. prop:natural-sod, l. 2624) -/
theorem ch_lam1 : ch lam1Obj = lam1 := by
  funext m
  simp [lam1Obj, ch_single, chG, lam1]

/-- `ch λ₂` is `CubicKTheory.lam2`.

v3: beyond (cf. prop:natural-sod, l. 2624) -/
theorem ch_lam2 : ch lam2Obj = lam2 := by
  funext m
  simp [lam2Obj, ch_single, chG, lam2]

theorem chi_O_eq (k : ℤ) (F : KObj) :
    (chiB (Finsupp.single (.inl k) 1) F : ℚ) = chi4 (chO4 k) (ch F) := by
  rw [chi_cast, ch_single, one_smul]; rfl

theorem cast_mem_012 {k : ℤ} (hk : k ∈ ({0, 1, 2} : Finset ℤ)) :
    (k : ℚ) ∈ ({0, 1, 2} : Finset ℚ) := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk ⊢
  rcases hk with rfl | rfl | rfl <;> norm_num

/-- **`λ₁ ∈ Ku(X)` in the model.**

v3: beyond (cf. prop:natural-sod, l. 2624) -/
theorem ku_lam1 : FourfoldData.model.Ku lam1Obj := by
  intro k hk
  have h := chi_O_eq k lam1Obj
  rw [ch_lam1, (lam_mem (k : ℚ) (cast_mem_012 hk)).1] at h
  exact_mod_cast h

/-- **`λ₂ ∈ Ku(X)` in the model.**

v3: beyond (cf. prop:natural-sod, l. 2624) -/
theorem ku_lam2 : FourfoldData.model.Ku lam2Obj := by
  intro k hk
  have h := chi_O_eq k lam2Obj
  rw [ch_lam2, (lam_mem (k : ℚ) (cast_mem_012 hk)).2] at h
  exact_mod_cast h

/-- `Γ̂Ch λ₁ ≠ 0` in the model (its rank is `3`). -/
theorem gch_lam1_ne_zero : FourfoldData.model.gch lam1Obj ≠ 0 := by
  intro h
  have h0 := congrArg (fun v : Coh ↦ v.1 0) h
  have hc : ch lam1Obj 0 = 3 := by rw [ch_lam1, lam1_eq]; rfl
  simp [FourfoldData.model, gchM, hc] at h0

end Model

/-! ### The canonical sectors -/

open Classical in
/-- The sectors `𝒜₀ = ker L`, `𝒜₉ = ℂ Γ̂ChO`, `𝒜_{9ζ₃²} = ℂ Γ̂ChO(1)`, `𝒜_{9ζ₃} = ℂ Γ̂ChO(−1)`,
`𝒜_u = 0` otherwise.

v3: beyond (cf. prop:natural-sod, l. 2624) -/
noncomputable def secA (D : FourfoldData) (u : ℂ) : Submodule ℂ Coh :=
  if u = 0 then LinearMap.ker D.L
  else if u = 9 then Submodule.span ℂ {D.gch (D.O 0)}
  else if u = 9 * zeta3 ^ 2 then Submodule.span ℂ {D.gch (D.O 1)}
  else if u = 9 * zeta3 then Submodule.span ℂ {D.gch (D.O (-1))}
  else ⊥

theorem secA_zero (D : FourfoldData) : secA D 0 = LinearMap.ker D.L := by simp [secA]

theorem secA_cases (D : FourfoldData) (u : ℂ) :
    (u = 0 ∧ secA D u = LinearMap.ker D.L) ∨
      (u = 9 ∧ secA D u = Submodule.span ℂ {D.gch (D.O 0)}) ∨
      (u = 9 * zeta3 ^ 2 ∧ secA D u = Submodule.span ℂ {D.gch (D.O 1)}) ∨
      (u = 9 * zeta3 ∧ secA D u = Submodule.span ℂ {D.gch (D.O (-1))}) ∨ secA D u = ⊥ := by
  unfold secA
  split_ifs with ha hb hc hd
  · exact Or.inl ⟨ha, rfl⟩
  · exact Or.inr (Or.inl ⟨hb, rfl⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨hc, rfl⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hd, rfl⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))

theorem FourfoldData.mem_ker_L {D : FourfoldData} {v : Coh} :
    v ∈ LinearMap.ker D.L ↔ D.pair (D.gch (D.O 0)) v = 0 ∧ D.pair (D.gch (D.O 1)) v = 0 ∧
      D.pair v (D.gch (D.O (-1))) = 0 := by
  rw [LinearMap.mem_ker, D.L_apply]
  constructor
  · intro h
    exact ⟨by simpa using congrFun h 0, by simpa using congrFun h 1, by simpa using congrFun h 2⟩
  · rintro ⟨h0, h1, h2⟩
    ext i; fin_cases i <;> simp [h0, h1, h2]

/-- **The canonical sectors satisfy `SectorData`** for every `D : FourfoldData` and
`0 < θ < π/6`: `𝒜₀ = ker L`, the three lines spanned by `Γ̂ChO`, `Γ̂ChO(1)`, `Γ̂ChO(−1)`.

v3: beyond (cf. prop:natural-sod, l. 2624) -/
noncomputable def canonicalSectors (D : FourfoldData) {θ : ℝ} (h0 : 0 < θ)
    (h1 : θ < Real.pi / 6) : SectorData D θ where
  A := secA D
  finrank_A0 := by rw [secA_zero, D.finrank_ker_L]
  line_9 := by
    simp only [secA, show (9 : ℂ) ≠ 0 by norm_num, ↓reduceIte]
    exact Submodule.mem_span_singleton_self _
  line_9z2 := by
    obtain ⟨s1, s2, s3⟩ := slopes h0 h1
    have n0 : (9 * zeta3 ^ 2 : ℂ) ≠ 0 := fun h ↦ by rw [h] at s3; linarith
    have n9 : (9 * zeta3 ^ 2 : ℂ) ≠ 9 := fun h ↦ by rw [h] at s3; linarith
    simp only [secA, n0, n9, ↓reduceIte]; exact Submodule.mem_span_singleton_self _
  line_9z := by
    obtain ⟨s1, s2, s3⟩ := slopes h0 h1
    have n0 : (9 * zeta3 : ℂ) ≠ 0 := fun h ↦ by rw [h] at s1; linarith
    have n9 : (9 * zeta3 : ℂ) ≠ 9 := fun h ↦ by rw [h] at s1; linarith
    have n2 : (9 * zeta3 : ℂ) ≠ 9 * zeta3 ^ 2 := fun h ↦ by rw [h] at s1; linarith
    simp only [secA, n0, n9, n2, ↓reduceIte]
    exact Submodule.mem_span_singleton_self _
  orth := by
    intro u u' hs α hα β hβ
    obtain ⟨s1, s2, s3⟩ := slopes h0 h1
    obtain ⟨c01, c11, c10⟩ : D.chi (D.O 0) (D.O (-1)) = 0 ∧ D.chi (D.O 1) (D.O (-1)) = 0 ∧
        D.chi (D.O 1) (D.O 0) = 0 :=
      ⟨D.order_semiorth.1, D.order_semiorth.2.1, D.order_semiorth.2.2.1⟩
    have p01 : D.pair (D.gch (D.O 0)) (D.gch (D.O (-1))) = 0 := by rw [D.hrr, c01]; simp
    have p11 : D.pair (D.gch (D.O 1)) (D.gch (D.O (-1))) = 0 := by rw [D.hrr, c11]; simp
    have p10 : D.pair (D.gch (D.O 1)) (D.gch (D.O 0)) = 0 := by rw [D.hrr, c10]; simp
    rcases secA_cases D u' with ⟨rfl, h'⟩ | ⟨rfl, h'⟩ | ⟨rfl, h'⟩ | ⟨rfl, h'⟩ | h' <;>
      rw [h'] at hβ <;>
      rcases secA_cases D u with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | h <;>
      rw [h] at hα <;>
      try first
        | (exfalso; linarith)
        | (rw [(Submodule.mem_bot ℂ).mp hα]; simp)
        | (rw [(Submodule.mem_bot ℂ).mp hβ]; simp)
    -- the six remaining cases `c_u > c_{u'}`
    · obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hα
      simp [(FourfoldData.mem_ker_L.mp hβ).1]
    · obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hα
      simp [(FourfoldData.mem_ker_L.mp hβ).2.1]
    · obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hα
      obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hβ
      simp [p10]
    · obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hβ
      simp [(FourfoldData.mem_ker_L.mp hα).2.2]
    · obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hα
      obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hβ
      simp [p01]
    · obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hα
      obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hβ
      simp [p11]

/-- **The hypotheses of `natural_sod_two` are satisfiable:** for `0 < θ < π/6` there are
`D : FourfoldData` (the model) and `S : SectorData D θ` (the canonical sectors), and `𝒜₀(θ)`
contains the nonzero class `Γ̂Ch λ₁`, `λ₁ ∈ Ku(X)`.

v3: beyond (cf. prop:natural-sod, l. 2624) -/
theorem natural_sod_two_consistent {θ : ℝ} (h0 : 0 < θ) (h1 : θ < Real.pi / 6) :
    ∃ (D : FourfoldData) (S : SectorData D θ) (E : D.Obj),
      D.Ku E ∧ D.gch E ≠ 0 ∧ D.gch E ∈ S.A 0 :=
  ⟨FourfoldData.model, canonicalSectors _ h0 h1, Model.lam1Obj, Model.ku_lam1,
    Model.gch_lam1_ne_zero,
    (natural_sod_two (canonicalSectors _ h0 h1) h0 h1).2.2 _ Model.ku_lam1⟩

end K3Atoms.NaturalSOD
