/-
Copyright (c) 2026 Mark Raugas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import K3Atoms.CubicKTheory

/-!
# The Beilinson-type resolution of `N_x` on a cubic fourfold

Supports arXiv:2608.12191v4: Proposition `prop:fourfold-obstruction` and Lemma
`lem:Nx-resolution`: the exact parts of the proof that
`N_x ≅ [Λ²V' ⊗ O → V' ⊗ O(1) → O(2)]` (degrees `−2, −1, 0`; `V' ⊂ H⁰(O(1))` the five linear
forms vanishing at `x`) is the projection of `O_x` to `⟨O, O(1), O(2)⟩`, and that
`⟨O[2], O(1)[1], O(2)⟩` is the only heart of the form `⟨O[a], O(1)[b], O(2)[c]⟩` containing it.

## Main results

* `koszul_strand`: the degree-`d` strand `Λ²V' ⊗ S_{d−2} → V' ⊗ S_{d−1} → S_d` of the Koszul
  complex of `V'` in `S = Sym H⁰(O(1))` (six variables) has Euler characteristic `1` for
  `d = 0, 1, 2` (it is exact except for `S_d/(V')_d = ℂ`, the evaluation at `x`, and, for
  `d ≤ 2`, all of the full strand);
* `Nx_class`: `[N_x] = 10[O] − 5[O(1)] + [O(2)]` has `χ(O(i), N_x) = χ(O(i), O_x) = 1`,
  `i = 0, 1, 2`, and `Nx_class_unique`: it is the only combination of `[O], [O(1)], [O(2)]`
  with these values;
* `chi_Nx_O`: `χ(N_x, O) = 10`, the dimension of `RHom(N_x, O) = Λ²V'^∨[−2]`;
* `heart_unique`: the degree bookkeeping — `RHom(O(2)[c], N_x) = ℂ[−c]` and
  `RHom(N_x, O[a]) = ℂ¹⁰[a − 2]` must sit in degree `0`, the heart axiom
  `Hom^{<0} = 0` between the simples gives `a ≥ b ≥ c`, and the class gives `b` odd — forces
  `(a, b, c) = (2, 1, 0)`.

## Implementation notes

The exactness of the Koszul strands (a regular sequence), the cohomology vanishing
`H^•(O_X(k)) = H⁰` for `k ≥ −2`, the uniqueness of the projection triangle and the
filtration of objects of an extension-closed category are not formalised; they are in the
paper. Classes are those of `K3Atoms.CubicKTheory` (`chi4`, `chO4`, `cls5`).

## References

* arXiv:2608.12191v4, Proposition `prop:fourfold-obstruction`, Lemma `lem:Nx-resolution`
-/

@[expose] public section

namespace K3Atoms.CubicFourfoldBeilinson

open K3Atoms.CubicKTheory

/-- `dim S_k = C(k + 5, 5)` (`S = ℂ[x₀, …, x₅]`), zero for `k < 0`. -/
def dimS (k : ℤ) : ℤ := if k < 0 then 0 else ((k.toNat + 5).choose 5 : ℤ)

/-- **The Koszul strands in degrees `0, 1, 2`:** `Σ_{j ≤ 2} (−1)^j C(5, j) dim S_{d−j} = 1`. -/
theorem koszul_strand :
    ∀ d ∈ ({0, 1, 2} : Finset ℤ),
      dimS d - 5 * dimS (d - 1) + 10 * dimS (d - 2) = 1 := by
  intro d hd
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl <;> decide

/-- For `d ≤ 2` the truncation `j ≤ 2` is the whole strand: `C(5, j) dim S_{d−j} = 0` for
`j > d`, so the full Koszul strand has the same Euler characteristic. -/
theorem koszul_strand_full :
    ∀ d ∈ ({0, 1, 2} : Finset ℤ),
      (∑ j ∈ Finset.range 6, (-1 : ℤ) ^ j * (Nat.choose 5 j : ℤ) * dimS (d - j)) = 1 := by
  intro d hd
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl <;> decide

/-- The point class `h⁴/3` on `X`. -/
def ptX : ℕ → ℚ := cls5 0 0 0 0 (1 / 3)

/-- `[N_x] = 10[O] − 5[O(1)] + [O(2)]`. -/
def Nx : ℕ → ℚ := fun m ↦ 10 * chO4 0 m - 5 * chO4 1 m + chO4 2 m

/-- **`χ(O(i), N_x) = χ(O(i), O_x) = 1`** for `i = 0, 1, 2`: `K^x = cone(N_x → O_x)` is in
`⟨O, O(1), O(2)⟩^⊥` numerically. -/
theorem Nx_class :
    chi4 (chO4 0) Nx = 1 ∧ chi4 (chO4 1) Nx = 1 ∧ chi4 (chO4 2) Nx = 1 ∧
      chi4 (chO4 0) ptX = 1 ∧ chi4 (chO4 1) ptX = 1 ∧ chi4 (chO4 2) ptX = 1 := by
  have hN : Nx = cls5 6 (-3) (-1 / 2) (1 / 2) (11 / 24) := by
    funext m; rcases m with _ | _ | _ | _ | _ | m <;> simp [Nx, chO4, cls5] <;> norm_num
  rw [hN]; simp only [chO4, ptX, chi4_cls]; norm_num

/-- **The class is determined:** `χ(O(i), n₀[O] + n₁[O(1)] + n₂[O(2)]) = 1` for `i = 0, 1, 2`
forces `(n₀, n₁, n₂) = (10, −5, 1)` (the matrix `χ(O(i), O(j))` is unitriangular). -/
theorem Nx_class_unique (n₀ n₁ n₂ : ℚ)
    (h : ∀ i ∈ ({0, 1, 2} : Finset ℚ),
      chi4 (chO4 i) (fun m ↦ n₀ * chO4 0 m + n₁ * chO4 1 m + n₂ * chO4 2 m) = 1) :
    n₀ = 10 ∧ n₁ = -5 ∧ n₂ = 1 := by
  have e : (fun m ↦ n₀ * chO4 0 m + n₁ * chO4 1 m + n₂ * chO4 2 m) =
      cls5 (n₀ + n₁ + n₂) (n₁ + 2 * n₂) (n₁ / 2 + 2 * n₂) (n₁ / 6 + 4 * n₂ / 3)
        (n₁ / 24 + 2 * n₂ / 3) := by
    funext m; rcases m with _ | _ | _ | _ | _ | m <;> simp [chO4, cls5] <;> ring
  have h0 := h 0 (by simp); have h1 := h 1 (by simp); have h2 := h 2 (by simp)
  rw [e] at h0 h1 h2
  simp only [chO4, chi4_cls] at h0 h1 h2
  refine ⟨?_, ?_, ?_⟩ <;> linarith

/-- **`χ(N_x, O) = 10`**, consistent with `RHom(N_x, O) = Λ²V'^∨[−2]` (the dual complex
`O(−2) → V'^∨ ⊗ O(−1) → Λ²V'^∨ ⊗ O` in degrees `0, 1, 2`, and `H^•(O_X(−1)) = H^•(O_X(−2)) = 0`). -/
theorem chi_Nx_O : chi4 Nx (chO4 0) = 10 := by
  have hN : Nx = cls5 6 (-3) (-1 / 2) (1 / 2) (11 / 24) := by
    funext m; rcases m with _ | _ | _ | _ | _ | m <;> simp [Nx, chO4, cls5] <;> norm_num
  rw [hN]; simp only [chO4, chi4_cls]; norm_num

/-- **The heart is unique.** If `RHom(O(2)[c], N_x) = ℂ[−c]` and `RHom(N_x, O[a]) = ℂ¹⁰[a − 2]` are
concentrated in degree `0` (as they are for any object of the extension closure of
`O[a], O(1)[b], O(2)[c]`, since `RHom(O(j), O(i)) = 0` for `j > i`), the closure is a heart
(`Hom^{<0}(O[a], O(1)[b]) = Hom^{<0}(O(1)[b], O(2)[c]) = 0`, i.e. `a ≥ b ≥ c`, as
`Hom^•(O(i), O(i + 1))` sits in degree `0`), and the coefficient `(−1)^b·m₁ = −5`, `m₁ ≥ 0`, of
`[O(1)]` makes `b` odd, then `(a, b, c) = (2, 1, 0)`. -/
theorem heart_unique (a b c : ℤ) (hc : c = 0) (ha : a - 2 = 0) (hab : b ≤ a) (hbc : c ≤ b)
    (hodd : Odd b) : a = 2 ∧ b = 1 ∧ c = 0 := by
  obtain ⟨k, rfl⟩ := hodd
  omega

/-- The parities of the three multiplicities: in the closure of `O[a], O(1)[b], O(2)[c]`,
`[N_x] = m₀(−1)^a[O] + m₁(−1)^b[O(1)] + m₂(−1)^c[O(2)]` with `mᵢ ≥ 0`; comparing with
`10, −5, 1` gives `m = (10, 5, 1)` and `a, c` even, `b` odd. -/
theorem parities (a b c : ℕ) (m₀ m₁ m₂ : ℤ) (h₀ : 0 ≤ m₀) (h₁ : 0 ≤ m₁) (h₂ : 0 ≤ m₂)
    (e₀ : (-1 : ℤ) ^ a * m₀ = 10) (e₁ : (-1 : ℤ) ^ b * m₁ = -5) (e₂ : (-1 : ℤ) ^ c * m₂ = 1) :
    Even a ∧ Odd b ∧ Even c ∧ m₀ = 10 ∧ m₁ = 5 ∧ m₂ = 1 := by
  rcases Nat.even_or_odd a with ha | ha <;> rcases Nat.even_or_odd b with hb | hb <;>
    rcases Nat.even_or_odd c with hc | hc <;>
    simp only [ha.neg_one_pow, hb.neg_one_pow, hc.neg_one_pow, one_mul, neg_one_mul] at e₀ e₁ e₂ <;>
    first
      | exact ⟨ha, hb, hc, by omega, by omega, by omega⟩
      | omega

end K3Atoms.CubicFourfoldBeilinson
