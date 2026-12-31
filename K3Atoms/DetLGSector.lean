module

public import Mathlib
public import K3Atoms.DetLG

/-!
# The sector condition on the zeros from the Liouville–Green argument

Prop. `prop:det-log2` and Cor. `cor:det-golden` are proved in `det_log2_golden_of_lead` (and,
with `WKBLead` built from the Liouville–Green argument, in `det_log2_golden_of_lg`) under an
extra hypothesis: the zeros `−λ_i` of `D` lie in a closed sector, `|arg λ_i| ≤ π − δ` for one
`δ > 0`. Here that hypothesis is **derived** from the zero-free region of
Theorem `thm:det-lg` (v3, App. `app:det-lg`; `LiouvilleNormalForm.det_ne_zero`):

* a zero `a = −λ_i` with `|a|^{5/4} > V / log(3/2)` has `|arg a| ≥ 2π/5`, hence
  `|arg λ_i| ≤ 3π/5`;
* only finitely many `λ_i` lie in a disc (the series `∑ |λ_i|^{−σ}` converges for `σ > σ₀`),
  and each of them has `|arg λ_i| < π`, since `ZeroData` already asks `arg λ_i < 3π/5`.

So the sector hypothesis disappears from the golden-ratio theorem
(`det_log2_golden_of_lg_no_sec`): what remains is exactly the setting of the Mellin lemma
(v3, Lemma `lem:det-mellin`) plus the two Liouville–Green inputs.

## Main results

* `ZeroData.finite_norm_le`: finitely many `λ_i` in every disc;
* `ZeroData.eq_zero_neg_lam`: `D(−λ_i) = 0` when the zeros of `D` are the `−λ_i`;
* `abs_arg_neg_le`: `2π/5 ≤ |arg w|` implies `|arg (−w)| ≤ 3π/5`;
* `exists_sector_of_lg`: the sector condition `|arg λ_i| ≤ π − δ` from the zero-free region;
* `ZeroData.ne_zero_pos`: no zeros of `D` on `(0, ∞)`, from the zero data alone;
* `det_log2_golden_of_lg_no_sec`: `det_log2_golden_of_lg` without the sector hypothesis.

## References

* arXiv:2608.12191 (v3), Prop. `prop:det-log2`, Cor. `cor:det-golden`; App. `app:det-lg` (Theorem
  `thm:det-lg`, Lemma `lem:det-mellin`)
-/

@[expose] public section

namespace K3Atoms.DetLG

open Complex Filter Topology Set SpecialValues K3Atoms.HWKB K3Atoms.ZetaReflection

open scoped goldenRatio

/-! ### Finiteness and the zeros of `D` -/

/-- Only finitely many points of a zero family lie in any disc `|λ| ≤ R` (from the convergence
of `∑ |λ_i|^{−σ}` for some `σ > max(σ₀, 0)`). -/
theorem _root_.K3Atoms.ZetaReflection.ZeroData.finite_norm_le {ι : Type*} (Z : ZeroData ι)
    (R : ℝ) :
    {i | ‖Z.lam i‖ ≤ R}.Finite := by
  set σ : ℝ := max Z.σ₀ 0 + 1 with hσ
  have hσ0 : 0 < σ := by positivity
  have hs := Z.summable σ (by rw [hσ]; linarith [le_max_left Z.σ₀ 0])
  set R' : ℝ := max R 1 with hR'
  have hR'0 : 0 < R' := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hpos : 0 < R' ^ (-σ) := Real.rpow_pos_of_pos hR'0 _
  have hev := hs.tendsto_cofinite_zero.eventually (gt_mem_nhds hpos)
  rw [Filter.eventually_cofinite] at hev
  refine hev.subset fun i hi ↦ ?_
  simp only [mem_ofPred_eq, not_lt] at hi ⊢
  have hl : 0 < ‖Z.lam i‖ := norm_pos_iff.mpr (Z.lam_ne_zero i)
  exact Real.rpow_le_rpow_of_nonpos hl (hi.trans (le_max_left _ _)) (by linarith)

/-- Every point of a zero family satisfies `|arg λ_i| < π` (from `arg λ_i < 3π/5`). -/
theorem _root_.K3Atoms.ZetaReflection.ZeroData.abs_arg_lt_pi {ι : Type*} (Z : ZeroData ι)
    (i : ι) :
    |arg (Z.lam i)| < Real.pi := by
  have h := Z.arg_lt i
  exact abs_lt.mpr ⟨neg_pi_lt_arg _, by linarith [Real.pi_pos]⟩

/-- If the zeros of `D` are the points `−λ_i` (with multiplicity), then `D(−λ_i) = 0` for
every `i`. -/
theorem _root_.K3Atoms.ZetaReflection.ZeroData.eq_zero_neg_lam {ι : Type*} (Z : ZeroData ι)
    {D : ℂ → ℂ} (hzeros : ∀ z, analyticOrderAt D z = ({i | -Z.lam i = z}.ncard : ℕ∞)) (i : ι) :
    D (-Z.lam i) = 0 := by
  have hfin : {j | -Z.lam j = -Z.lam i}.Finite := by
    refine (Z.finite_norm_le ‖Z.lam i‖).subset fun j hj ↦ ?_
    simp only [mem_ofPred_eq, neg_inj] at hj ⊢
    rw [hj]
  have hpos : 0 < {j | -Z.lam j = -Z.lam i}.ncard :=
    (Set.ncard_pos hfin).mpr ⟨i, rfl⟩
  by_contra hne
  have h0 : analyticOrderAt D (-Z.lam i) = 0 :=
    analyticOrderAt_eq_zero.mpr (Or.inr hne)
  rw [hzeros] at h0
  have : {j | -Z.lam j = -Z.lam i}.ncard = 0 := by exact_mod_cast h0
  omega

/-- A family with `|arg λ_i| ≤ π − δ₀` outside a disc lies in a closed sector
`|arg λ_i| ≤ π − δ` for some `δ > 0` (the finitely many points in the disc each have
`|arg λ_i| < π`). -/
theorem _root_.K3Atoms.ZetaReflection.ZeroData.exists_sector_of_far {ι : Type*} (Z : ZeroData ι)
    {R δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (hfar : ∀ i, R < ‖Z.lam i‖ → |arg (Z.lam i)| ≤ Real.pi - δ₀) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ i, |arg (Z.lam i)| ≤ Real.pi - δ := by
  set S := (Z.finite_norm_le R).toFinset with hS
  set f : ι → ℝ := fun i ↦ Real.pi - |arg (Z.lam i)| with hf
  have hfpos : ∀ i, 0 < f i := fun i ↦ by simp only [hf]; linarith [Z.abs_arg_lt_pi i]
  by_cases hne : S.Nonempty
  · obtain ⟨j, -, hj⟩ := S.exists_min_image f hne
    refine ⟨min δ₀ (f j), lt_min hδ₀ (hfpos j), fun i ↦ ?_⟩
    by_cases hi : ‖Z.lam i‖ ≤ R
    · have hiS : i ∈ S := by rw [hS, Set.Finite.mem_toFinset]; exact hi
      have := hj i hiS
      simp only [hf] at this
      linarith [min_le_right δ₀ (f j)]
    · linarith [hfar i (not_le.mp hi), min_le_left δ₀ (f j)]
  · refine ⟨δ₀, hδ₀, fun i ↦ hfar i (not_le.mp fun hi ↦ hne ⟨i, ?_⟩)⟩
    rw [hS, Set.Finite.mem_toFinset]
    exact hi

/-! ### The argument of `−w` -/

/-- If `2π/5 ≤ |arg w|` then `|arg (−w)| ≤ 3π/5`. -/
theorem abs_arg_neg_le {w : ℂ} (hw : w ≠ 0) (h : 2 * Real.pi / 5 ≤ |arg w|) :
    |arg (-w)| ≤ 3 * Real.pi / 5 := by
  have hpi := Real.pi_pos
  have hle := arg_le_pi w
  have hlt := neg_pi_lt_arg w
  rcases lt_trichotomy w.im 0 with him | him | him
  · rw [arg_neg_eq_arg_add_pi_of_im_neg him]
    have hneg : arg w < 0 := arg_neg_iff.mpr him
    rw [abs_of_neg hneg] at h
    rw [abs_le]; constructor <;> linarith
  · have hre : w.re ≠ 0 := fun hre ↦ hw (Complex.ext hre him)
    rcases lt_or_gt_of_ne hre with hre | hre
    · have h0 : arg (-w) = 0 := arg_eq_zero_iff.mpr ⟨by simp; linarith, by simp [him]⟩
      rw [h0, abs_zero]; positivity
    · have h0 : arg w = 0 := arg_eq_zero_iff.mpr ⟨hre.le, him⟩
      rw [h0, abs_zero] at h
      linarith
  · rw [arg_neg_eq_arg_sub_pi_of_im_pos him]
    have hnn : 0 ≤ arg w := arg_nonneg_iff.mpr him.le
    rw [abs_of_nonneg hnn] at h
    rw [abs_le]; constructor <;> linarith

/-! ### The sector condition from the zero-free region -/

/-- **The sector condition on the zeros, derived** (from Theorem `thm:det-lg`, v3,
App. `app:det-lg`): if the zeros of `D` are the `−λ_i` of a zero family, `D` has a Liouville
normal form, and the Liouville–Green theorem on a line holds, then
`|arg λ_i| ≤ π − δ` for some `δ > 0`. Zeros `a = −λ_i` with `|a|^{5/4} > V / log(3/2)` avoid the
sector `|arg a| < 2π/5` (`LiouvilleNormalForm.det_ne_zero`), so `|arg λ_i| ≤ 3π/5`; the finitely
many others have `|arg λ_i| < π`.

v3-note: this is the sector hypothesis of the Lean versions of Prop. prop:det-log2 (absent from
v3, where it is implicit in the zero data), here derived.

v3: beyond (cf. prop:det-log2, l. 5791) -/
theorem exists_sector_of_lg {ι : Type*} (Z : ZeroData ι) {D : ℂ → ℂ}
    (hzeros : ∀ z, analyticOrderAt D z = ({i | -Z.lam i = z}.ncard : ℕ∞))
    (N : LiouvilleNormalForm D) (hV : VolterraLG) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ i, |arg (Z.lam i)| ≤ Real.pi - δ := by
  have hlog : 0 < Real.log (3 / 2) := Real.log_pos (by norm_num)
  have hev : ∀ᶠ r : ℝ in atTop, N.V < Real.log (3 / 2) * r ^ (5 / 4 : ℝ) :=
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 5 / 4)).const_mul_atTop hlog).eventually_gt_atTop
      _
  obtain ⟨R, hR⟩ := eventually_atTop.mp hev
  refine Z.exists_sector_of_far (R := R) (δ₀ := 2 * Real.pi / 5) (by positivity) fun i hi ↦ ?_
  have hl := Z.lam_ne_zero i
  have ha : -Z.lam i ≠ 0 := neg_ne_zero.mpr hl
  have hD0 := Z.eq_zero_neg_lam hzeros i
  have harg : 2 * Real.pi / 5 ≤ |arg (-Z.lam i)| := by
    by_contra hlt
    refine N.det_ne_zero hV ha (not_le.mp hlt) ?_ hD0
    rw [norm_neg]
    exact hR _ hi.le
  have := abs_arg_neg_le ha harg
  rw [neg_neg] at this
  linarith

/-- **Prop. `prop:det-log2` and Cor. `cor:det-golden` from the Liouville–Green argument, without
the sector hypothesis**: `det_log2_golden_of_lg` with the sector condition on the zeros derived
(`exists_sector_of_lg`). Hypotheses: a zero family with `σ₀ < 2`, `D` entire of order `< 2` with
zeros the `−λ_i` and Sibuya's value `D(0)`, the Liouville normal form of `D`, and the
Liouville–Green theorem on a line. The continuation `ζc` reaches `{Re s > −5/4} \ {5/4}`.

v3-note: `(H_WKB)` is replaced by `VolterraLG` and `LiouvilleNormalForm`, as in v3; no sector
hypothesis on the zeros beyond the branch condition `arg λ < 3π/5` of the zero data.

v3: eq:det-zeta0, l. 4994; prop:det-log2, l. 5791; cor:det-golden, l. 5824 -/
theorem det_log2_golden_of_lg_no_sec {ι : Type*} (Z : ZeroData ι) (hσ : Z.σ₀ < 2) {D : ℂ → ℂ}
    (hD : Differentiable ℂ D) {ρ : ℝ} (hρ : ρ < 2) (hDo : TauCeti.OrderLE D ρ)
    (hzeros : ∀ z, analyticOrderAt D z = ({i | -Z.lam i = z}.ncard : ℕ∞))
    (hsib : D 0 = (1 + ω) * (2 * exp (-(Real.pi * I / 10))))
    (N : LiouvilleNormalForm D) (hV : VolterraLG) :
    ∃ (ζc : ℂ → ℂ) (C : ZetaContinuation Z ζc),
      (∀ s : ℂ, -(5 / 4 : ℝ) < s.re → s ≠ 5 / 4 → s ∈ C.U) ∧
      ζc 0 = 0 ∧ DetHadamard.kappa1 D (ζc 1) = 0 ∧
      (DetHadamard.kappa0 D (deriv ζc 0)).re = Real.log 2 ∧
      (∀ a, ‖D a‖ = 2 * ‖DetHadamard.zetaDet Z.lam (deriv ζc 0) (ζc 1) a‖) ∧
      deriv ζc 0 = -(Real.log φ : ℂ) ∧ exp (DetHadamard.kappa0 D (deriv ζc 0)) = 2 * e10 ∧
      ∃ k : ℤ, DetHadamard.kappa0 D (deriv ζc 0) =
        Real.log 2 + Real.pi * I / 10 + k * (2 * Real.pi * I) := by
  obtain ⟨δ, hδ, hsec⟩ := exists_sector_of_lg Z hzeros N hV
  exact det_log2_golden_of_lg Z hσ hδ hsec hD hρ hDo hzeros hsib N hV

/-- **No zeros of `D` on `(0, ∞)`** when the zeros of the entire function `D` are the `−λ_i` of
a zero family: a zero `a > 0` would give `λ_i = −a`, with `arg λ_i = π`, against the branch
condition `arg λ_i < 3π/5`. (The `[Nis, Prop. 5.1]` input of the v3 proof is thus part of
the zero data.) -/
theorem _root_.K3Atoms.ZetaReflection.ZeroData.ne_zero_pos {ι : Type*} (Z : ZeroData ι)
    {D : ℂ → ℂ} (hD : Differentiable ℂ D)
    (hzeros : ∀ z, analyticOrderAt D z = ({i | -Z.lam i = z}.ncard : ℕ∞)) {a : ℝ} (ha : 0 < a) :
    D a ≠ 0 := by
  have hempty : {i | -Z.lam i = (a : ℂ)} = ∅ := by
    ext i
    simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
    intro hi
    have hl : Z.lam i = ((-a : ℝ) : ℂ) := by push_cast; linear_combination -hi
    have harg := Z.arg_lt i
    rw [hl, arg_ofReal_of_neg (by linarith)] at harg
    linarith [Real.pi_pos]
  have h0 := hzeros a
  rw [hempty, ncard_empty, Nat.cast_zero] at h0
  rcases analyticOrderAt_eq_zero.mp h0 with h | h
  · exact absurd (hD.analyticAt _) h
  · exact h

end K3Atoms.DetLG
