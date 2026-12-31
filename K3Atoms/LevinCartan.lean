module

public import Mathlib
public import K3Atoms.LevinSingleRay

/-!
# The Boutroux–Cartan lemma and `C₀`-sets

Part of the Levin growth theory (Levin, Ch. I §7).

## Main results

* `card_filter_dist_lt_of_cartan`: Cartan's selection of discs at a fixed scale `a`.
* `boutroux_cartan`: **the Boutroux–Cartan lemma** (Levin, Ch. I §7, Thm 1): for finitely many
  points `z_k` (with repetitions) and `H > 0`, at most `n` closed discs with radii summing to at
  most `2H` cover every `w` with `∏ₖ |w − z_k| ≤ (H/e)^n`.
* `IsC0Set.mono`, `IsC0Set.union`, `isC0Set_of_isBounded`, `isC0Set_of_countable`: subsets,
  finite unions and bounded sets are `C₀`-sets (`K3Atoms.DetTwoRay.IsC0Set`), and the discs may
  be indexed by any countable type.
* `IsC0Set.tendsto_volume_norm_image`: the moduli `{|z| : z ∈ E}` of a `C₀`-set have zero
  relative linear measure; `IsC0Set.tendsto_volume_ray`: so does its trace on every ray.
* `IsC0Set.eventually_exists_radius`: for `ε > 0` and all large `R`, some circle `|z| = r`,
  `R ≤ r ≤ (1 + ε) R`, misses the `C₀`-set.
* `boutroux_cartan_log`: the logarithmic form for `∏ₖ (1 − w / a_k)`, `|a_k| ≤ B`:
  `∑ₖ log |1 − w / a_k| > n log (H / (e B))` outside the discs.
* `isC0Set_of_dyadic`: a set covered by finite families of discs `D_j` with centers
  `|c| ≥ 2^j / A` and radii summing to `o(2^j)` is a `C₀`-set (Levin's assembly of the
  exceptional set from Boutroux–Cartan discs over dyadic annuli).
* `exists_isC0Set_diagonal`, `exists_isC0Set_of_forall_hasDiscDensityLE`: **diagonal unions**:
  exceptional sets of disc density `≤ ε` (`HasDiscDensityLE`), one for each accuracy `ε`, merge
  into a single `C₀`-set serving every `ε`.
* `exists_isC0Set_rayProduct_of_hasDiscDensityLE`, `single_ray_near_of_hasDiscDensityLE`: the
  near-ray statement (`K3Atoms.LevinNear.single_ray_near`) follows from the `ε`-wise estimate
  near the zero ray outside a set of disc density `≤ ε` (v3: lem:det-tworay, l. 5470).

## Implementation notes

The lemmas on `IsC0Set` live in the namespace `K3Atoms.DetTwoRay` of the definition (so that dot
notation works). The Boutroux–Cartan lemma is general (a Mathlib/Tau Ceti candidate) and carries
no paper tag. It is the tool for Levin's lower bound `log |P(z)| ≥ (h(arg z) − ε) |z|^ρ` outside a
`C₀`-set, the core of `K3Atoms.LevinNear.single_ray_near` (v3: lem:det-tworay, l. 5470).

The diagonal union removes the quantifier obstacle in that input (the `C₀`-set comes before
`ε`): for a fixed `ε` one may take Boutroux–Cartan discs over dyadic annuli with a fixed ratio
`H / R = σ(ε)`, a set of disc density `O(σ)` but not a `C₀`-set; what remains for
`single_ray_near` is exactly that `ε`-wise estimate near the zero ray (the hypothesis `hnear` of
`single_ray_near_of_hasDiscDensityLE`).

## References

* B. Ja. Levin, *Distribution of zeros of entire functions*, Ch. I §7.
* H. Cartan, *Sur les systèmes de fonctions holomorphes à variétés linéaires lacunaires et leurs
  applications*, Ann. Sci. ÉNS **45** (1928).
-/

@[expose] public section

namespace K3Atoms.LevinCartan

open Filter Topology Set Metric
open scoped ENNReal NNReal

/-! ### The Boutroux–Cartan lemma -/

section BoutrouxCartan

variable {ι : Type*}

/-- **Products from counting**: if fewer than `m` of the numbers `d k`, `k ∈ s`, are at most
`m a`, for every `m ≥ 1`, then `∏ₖ d k > n! aⁿ`, `n = #s` (the `m`-th smallest `d k` exceeds
`m a`). -/
theorem factorial_mul_pow_lt_prod {s : Finset ι} (hs : s.Nonempty) {d : ι → ℝ} {a : ℝ}
    (ha : 0 < a) (hd : ∀ m : ℕ, 1 ≤ m → (s.filter fun k ↦ d k ≤ m * a).card < m) :
    (s.card.factorial : ℝ) * a ^ s.card < ∏ k ∈ s, d k := by
  classical
  induction s using Finset.strongInduction with
  | H s ih =>
    obtain ⟨k₀, hk₀, hmax⟩ := s.exists_max_image d hs
    have hn : 1 ≤ s.card := hs.card_pos
    have hbig : (s.card : ℝ) * a < d k₀ := by
      by_contra h
      push Not at h
      have hsub : s ⊆ s.filter fun k ↦ d k ≤ s.card * a := fun k hk ↦
        Finset.mem_filter.2 ⟨hk, (hmax k hk).trans h⟩
      exact absurd (Finset.card_le_card hsub) (not_le.2 (hd _ hn))
    set s' := s.erase k₀ with hs'
    have hcard : s.card = s'.card + 1 := (Finset.card_erase_add_one hk₀).symm
    -- the bound for `s'`, including the empty case
    have hle : (s'.card.factorial : ℝ) * a ^ s'.card ≤ ∏ k ∈ s', d k := by
      rcases s'.eq_empty_or_nonempty with he | hne
      · simp [he]
      · refine (ih s' (Finset.erase_ssubset hk₀) hne fun m hm ↦ ?_).le
        exact (Finset.card_le_card
          (Finset.filter_subset_filter _ (Finset.erase_subset _ _))).trans_lt (hd m hm)
    have hpos : 0 < (s'.card.factorial : ℝ) * a ^ s'.card := by positivity
    rw [← Finset.mul_prod_erase s d hk₀, ← hs', hcard, Nat.factorial_succ, pow_succ]
    have h1 : ((s'.card + 1 : ℕ) : ℝ) * a < d k₀ := by rw [← hcard]; exact hbig
    calc (((s'.card + 1) * s'.card.factorial : ℕ) : ℝ) * (a ^ s'.card * a)
        = (((s'.card + 1 : ℕ) : ℝ) * a) * ((s'.card.factorial : ℝ) * a ^ s'.card) := by
          push_cast; ring
      _ ≤ (((s'.card + 1 : ℕ) : ℝ) * a) * ∏ k ∈ s', d k :=
          mul_le_mul_of_nonneg_left hle (by positivity)
      _ < d k₀ * ∏ k ∈ s', d k := mul_lt_mul_of_pos_right h1 (hpos.trans_le hle)

/-- **Cartan's selection of discs** at the scale `a > 0`: there are discs `B̄(c_j, 2 m_j a)`,
`m_j ≥ 1`, at most `#s` of them, with `∑ m_j ≤ #s` and each `B̄(c_j, m_j a)` containing some
`z_k`, such that outside all of them every disc `B̄(w, m a)`, `m ≥ 1`, contains fewer than `m`
of the points `z_k`, `k ∈ s` (counted with repetition).

The proof takes the largest `λ` such that some disc of radius `λ a` contains at least `λ` of the
points, removes the points of that disc and recurses (Levin's `λ`-discs). -/
theorem exists_discs_card_filter_dist_lt (z : ι → ℂ) {a : ℝ} (ha : 0 < a) (s : Finset ι) :
    ∃ D : List (ℂ × ℕ), D.length ≤ s.card ∧ (D.map Prod.snd).sum ≤ s.card ∧
      (∀ p ∈ D, 1 ≤ p.2 ∧ ∃ k ∈ s, dist (z k) p.1 ≤ p.2 * a) ∧
      ∀ w : ℂ, (∀ p ∈ D, 2 * p.2 * a < dist w p.1) →
        ∀ m : ℕ, 1 ≤ m → (s.filter fun k ↦ dist w (z k) ≤ m * a).card < m := by
  classical
  induction s using Finset.strongInduction with
  | H s ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs
    · exact ⟨[], by simp, by simp, by simp, fun w _ m hm ↦ by simp; omega⟩
    -- `P m`: some disc of radius `m a` contains at least `m` of the points
    set P : ℕ → Prop := fun m ↦ ∃ c : ℂ, m ≤ (s.filter fun k ↦ dist c (z k) ≤ m * a).card
      with hP
    have hn : 1 ≤ s.card := hs.card_pos
    have hP1 : P 1 := by
      obtain ⟨k, hk⟩ := hs
      refine ⟨z k, Finset.one_le_card.2 ⟨k, Finset.mem_filter.2 ⟨hk, ?_⟩⟩⟩
      simp [ha.le]
    set l := Nat.findGreatest P s.card with hl
    have hl1 : 1 ≤ l := Nat.le_findGreatest hn hP1
    obtain ⟨c, hc⟩ : P l := Nat.findGreatest_spec hn hP1
    set G := s.filter fun k ↦ dist c (z k) ≤ l * a with hG
    have hGs : G ⊆ s := Finset.filter_subset _ _
    have hGne : G.Nonempty := Finset.card_pos.1 (hl1.trans hc)
    have hss : s \ G ⊂ s := Finset.sdiff_ssubset hGs hGne
    obtain ⟨D, hDlen, hDsum, hDmem, hD⟩ := ih (s \ G) hss
    have hcard : (s \ G).card + G.card = s.card := Finset.card_sdiff_add_card_eq_card hGs
    refine ⟨(c, l) :: D, ?_, ?_, ?_, ?_⟩
    · simp only [List.length_cons]
      have := hGne.card_pos
      omega
    · simp only [List.map_cons, List.sum_cons]
      omega
    · intro p hp
      rcases List.mem_cons.1 hp with rfl | hp
      · obtain ⟨k, hk⟩ := hGne
        exact ⟨hl1, k, hGs hk, by rw [dist_comm]; exact (Finset.mem_filter.1 hk).2⟩
      · obtain ⟨h1, k, hk, hkd⟩ := hDmem p hp
        exact ⟨h1, k, Finset.sdiff_subset hk, hkd⟩
    · intro w hw m hm
      have hwc : 2 * l * a < dist w c := hw (c, l) List.mem_cons_self
      have hwD : ∀ p ∈ D, 2 * p.2 * a < dist w p.1 := fun p hp ↦ hw p (List.mem_cons_of_mem _ hp)
      rcases le_or_gt m l with hml | hlm
      · -- the points of the selected disc are farther than `l a ≥ m a` from `w`
        refine (Finset.card_le_card fun k hk ↦ ?_).trans_lt (hD w hwD m hm)
        obtain ⟨hks, hkw⟩ := Finset.mem_filter.1 hk
        refine Finset.mem_filter.2 ⟨Finset.mem_sdiff.2 ⟨hks, fun hkG ↦ ?_⟩, hkw⟩
        have hkc := (Finset.mem_filter.1 hkG).2
        have hml' : (m : ℝ) ≤ l := by exact_mod_cast hml
        have := dist_triangle w (z k) c
        rw [dist_comm (z k) c] at this
        nlinarith
      · -- maximality of `l`
        rcases le_or_gt m s.card with hms | hms
        · have hnot := Nat.findGreatest_is_greatest hlm hms
          simp only [hP, not_exists, not_le] at hnot
          exact hnot w
        · exact (Finset.card_filter_le _ _).trans_lt hms

/-- **The Boutroux–Cartan lemma** (Levin, Ch. I §7, Thm 1; Cartan 1928): for finitely many points
`z_k ∈ ℂ`, `k ∈ s` (repetitions allowed), `n = #s ≥ 1`, and `H > 0`, there are at most `n` closed
discs, with radii summing to at most `2H`, each meeting the points (its center within half its
radius of some `z_k`), such that `∏ₖ |w − z_k| > (H/e)^n` for every `w` outside their union. -/
theorem boutroux_cartan (z : ι → ℂ) {s : Finset ι} (hs : s.Nonempty) {H : ℝ} (hH : 0 < H) :
    ∃ D : List (ℂ × ℝ), D.length ≤ s.card ∧ (D.map Prod.snd).sum ≤ 2 * H ∧
      (∀ p ∈ D, 0 < p.2 ∧ ∃ k ∈ s, dist (z k) p.1 ≤ p.2 / 2) ∧
      ∀ w : ℂ, (∀ p ∈ D, w ∉ closedBall p.1 p.2) →
        (H / Real.exp 1) ^ s.card < ∏ k ∈ s, ‖w - z k‖ := by
  set n := s.card with hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hs.card_pos
  set a := H / n with ha_def
  have ha : 0 < a := div_pos hH hn0
  obtain ⟨D, hDlen, hDsum, hDmem, hD⟩ := exists_discs_card_filter_dist_lt z ha s
  refine ⟨D.map fun p ↦ (p.1, 2 * p.2 * a), by simpa using hDlen, ?_, ?_, ?_⟩
  · have hsum : ((D.map Prod.snd).sum : ℝ) ≤ n := by exact_mod_cast hDsum
    rw [Nat.cast_list_sum, List.map_map] at hsum
    rw [List.map_map]
    calc (D.map (Prod.snd ∘ fun p : ℂ × ℕ ↦ (p.1, 2 * p.2 * a))).sum
        = (D.map fun p : ℂ × ℕ ↦ (2 * a) * ((Nat.cast ∘ Prod.snd) p : ℝ)).sum := by
          congr 1; refine List.map_congr_left fun p _ ↦ ?_; simp; ring
      _ = 2 * a * (D.map (Nat.cast ∘ Prod.snd)).sum := List.sum_map_mul_left _ _ _
      _ ≤ 2 * a * n := by gcongr
      _ = 2 * H := by rw [ha_def]; field_simp
  · intro p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
    obtain ⟨h1, k, hk, hkd⟩ := hDmem q hq
    have h1' : (1 : ℝ) ≤ q.2 := by exact_mod_cast h1
    refine ⟨by positivity, k, hk, ?_⟩
    simp only
    linarith
  · intro w hw
    have hw' : ∀ p ∈ D, 2 * p.2 * a < dist w p.1 := fun p hp ↦ by
      have := hw _ (List.mem_map_of_mem (f := fun p : ℂ × ℕ ↦ (p.1, 2 * p.2 * a)) hp)
      simpa [mem_closedBall] using this
    have hlt := factorial_mul_pow_lt_prod hs ha (d := fun k ↦ dist w (z k)) (hD w hw')
    simp only [dist_eq_norm] at hlt
    refine lt_of_le_of_lt ?_ hlt
    -- `(H / e)^n ≤ n! (H / n)^n`, i.e. `n^n / n! ≤ e^n`
    have hexp := Real.pow_div_factorial_le_exp (n : ℝ) hn0.le n
    rw [← Real.exp_one_pow] at hexp
    have hfac : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
    have he : 0 < Real.exp 1 := Real.exp_pos 1
    rw [div_le_iff₀ hfac] at hexp
    rw [ha_def, div_pow, div_pow, div_le_iff₀ (by positivity), mul_comm, ← mul_assoc,
      ← mul_div_assoc, le_div_iff₀ (by positivity)]
    have hH' : 0 < H ^ n := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hexp hH'.le]

/-- **The Boutroux–Cartan lemma, logarithmic form** for products `∏ₖ (1 − w / a_k)`: for nonzero
points `a_k`, `k ∈ s`, of modulus at most `B`, and `H > 0`, outside at most `#s` closed discs with
radii summing to at most `2H` (each meeting the points),
`∑ₖ log |1 − w / a_k| > #s · log (H / (e B))`. -/
theorem boutroux_cartan_log (a : ι → ℂ) {s : Finset ι} (hs : s.Nonempty) {H B : ℝ}
    (hH : 0 < H) (ha0 : ∀ k ∈ s, a k ≠ 0) (haB : ∀ k ∈ s, ‖a k‖ ≤ B) :
    ∃ D : List (ℂ × ℝ), D.length ≤ s.card ∧ (D.map Prod.snd).sum ≤ 2 * H ∧
      (∀ p ∈ D, 0 < p.2 ∧ ∃ k ∈ s, dist (a k) p.1 ≤ p.2 / 2) ∧
      ∀ w : ℂ, (∀ p ∈ D, w ∉ closedBall p.1 p.2) →
        s.card * Real.log (H / (Real.exp 1 * B)) < ∑ k ∈ s, Real.log ‖1 - w / a k‖ := by
  obtain ⟨D, hDlen, hDsum, hDmem, hD⟩ := boutroux_cartan a hs hH
  refine ⟨D, hDlen, hDsum, hDmem, fun w hw ↦ ?_⟩
  have hprod := hD w hw
  obtain ⟨k₀, hk₀⟩ := hs
  have hB : 0 < B := (norm_pos_iff.2 (ha0 k₀ hk₀)).trans_le (haB k₀ hk₀)
  have hne : ∀ k ∈ s, ‖w - a k‖ ≠ 0 := by
    intro k hk h0
    have : ∏ k ∈ s, ‖w - a k‖ = 0 := Finset.prod_eq_zero hk h0
    rw [this] at hprod
    exact absurd hprod (not_lt.2 (by positivity))
  have hlog : (s.card : ℝ) * Real.log (H / Real.exp 1) < ∑ k ∈ s, Real.log ‖w - a k‖ := by
    rw [← Real.log_prod hne, ← Real.log_pow]
    exact Real.log_lt_log (by positivity) hprod
  have hlogB : ∑ k ∈ s, Real.log ‖a k‖ ≤ s.card * Real.log B := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun k hk ↦
      Real.log_le_log (norm_pos_iff.2 (ha0 k hk)) (haB k hk)
  have heq : ∑ k ∈ s, Real.log ‖1 - w / a k‖ =
      ∑ k ∈ s, Real.log ‖w - a k‖ - ∑ k ∈ s, Real.log ‖a k‖ := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have h0 := ha0 k hk
    rw [show (1 : ℂ) - w / a k = (a k - w) / a k by field_simp, norm_div, norm_sub_rev,
      Real.log_div (hne k hk) (norm_ne_zero_iff.2 h0)]
  rw [Real.log_div hH.ne' (Real.exp_pos 1).ne'] at hlog
  rw [heq, Real.log_div hH.ne' (by positivity), Real.log_mul (Real.exp_pos 1).ne' hB.ne']
  nlinarith

end BoutrouxCartan

/-! ### `C₀`-sets -/

section C0Set

open MeasureTheory K3Atoms.DetTwoRay

/-- The weighted count `∑_{|c_k| < R} s_k` of a family of discs. -/
noncomputable def discSum {κ : Type*} (c : κ → ℂ) (s : κ → ℝ≥0) (R : ℝ) : ℝ≥0∞ :=
  ∑' k, if ‖c k‖ < R then (s k : ℝ≥0∞) else 0

/-- `R ↦ ∑_{|c_k| < R} s_k` is monotone. -/
theorem discSum_mono {κ : Type*} (c : κ → ℂ) (s : κ → ℝ≥0) : Monotone (discSum c s) :=
  fun a b h ↦ tsum_le_tsum fun k ↦ by
    by_cases h₁ : ‖c k‖ < a
    · simp [h₁, h₁.trans_le h]
    · simp [h₁]

/-- A subset of a `C₀`-set is a `C₀`-set. -/
theorem _root_.K3Atoms.DetTwoRay.IsC0Set.mono {E F : Set ℂ} (hF : IsC0Set F) (h : E ⊆ F) :
    IsC0Set E := by
  obtain ⟨c, s, hc, hs⟩ := hF
  exact ⟨c, s, h.trans hc, hs⟩

/-- **`C₀`-sets from any countable family of discs**: the discs in the definition of `IsC0Set` may
be indexed by any countable type. -/
theorem isC0Set_of_countable {E : Set ℂ} {κ : Type*} [Countable κ] (c : κ → ℂ) (s : κ → ℝ≥0)
    (hE : E ⊆ ⋃ k, ball (c k) (s k))
    (hs : Tendsto (fun R : ℝ ↦ discSum c s R / ENNReal.ofReal R) atTop (𝓝 0)) : IsC0Set E := by
  classical
  let := Encodable.ofCountable κ
  set g : κ → ℕ := Encodable.encode
  have hg : Function.Injective g := Encodable.encode_injective
  refine ⟨Function.extend g c 0, Function.extend g s 0, fun z hz ↦ ?_, ?_⟩
  · obtain ⟨k, hk⟩ := mem_iUnion.1 (hE hz)
    exact mem_iUnion.2 ⟨g k, by rwa [hg.extend_apply, hg.extend_apply]⟩
  · refine hs.congr fun R ↦ ?_
    congr 1
    rw [discSum, ← hg.tsum_eq]
    · simp only [hg.extend_apply]
    · intro n hn
      by_contra hr
      have hr' : ¬∃ a, g a = n := hr
      rw [Function.mem_support, Function.extend_apply' _ _ _ hr',
        Function.extend_apply' _ _ _ hr'] at hn
      simp at hn

/-- The union of two `C₀`-sets is a `C₀`-set. -/
theorem _root_.K3Atoms.DetTwoRay.IsC0Set.union {E F : Set ℂ} (hE : IsC0Set E) (hF : IsC0Set F) :
    IsC0Set (E ∪ F) := by
  obtain ⟨c₁, s₁, hc₁, hs₁⟩ := hE
  obtain ⟨c₂, s₂, hc₂, hs₂⟩ := hF
  let c : Bool × ℕ → ℂ := fun p ↦ if p.1 then c₁ p.2 else c₂ p.2
  let s : Bool × ℕ → ℝ≥0 := fun p ↦ if p.1 then s₁ p.2 else s₂ p.2
  refine isC0Set_of_countable c s (union_subset (hc₁.trans ?_) (hc₂.trans ?_)) ?_
  · exact iUnion_subset fun k ↦ subset_iUnion_of_subset (true, k) subset_rfl
  · exact iUnion_subset fun k ↦ subset_iUnion_of_subset (false, k) subset_rfl
  · have := hs₁.add hs₂
    rw [add_zero] at this
    refine this.congr fun R ↦ ?_
    rw [← ENNReal.add_div]
    congr 1
    rw [discSum, tsum_prod (f := fun b k ↦ if ‖c (b, k)‖ < R then (s (b, k) : ℝ≥0∞) else 0),
      tsum_fintype (f := fun b : Bool ↦ ∑' k : ℕ,
        if ‖c (b, k)‖ < R then (s (b, k) : ℝ≥0∞) else 0), Fintype.sum_bool]
    simp [c, s]

/-- A bounded set is a `C₀`-set. -/
theorem isC0Set_of_isBounded {E : Set ℂ} (hE : Bornology.IsBounded E) : IsC0Set E := by
  obtain ⟨r, hr⟩ := hE.subset_ball 0
  refine isC0Set_of_countable (κ := Unit) (fun _ ↦ 0) (fun _ ↦ r.toNNReal) (fun z hz ↦ ?_) ?_
  · exact mem_iUnion.2 ⟨(), ball_subset_ball (Real.le_coe_toNNReal r) (hr hz)⟩
  · have h0 : Tendsto (fun R : ℝ ↦ (r.toNNReal : ℝ≥0∞) / ENNReal.ofReal R) atTop (𝓝 0) := by
      simpa using ENNReal.Tendsto.const_div ENNReal.tendsto_ofReal_atTop
        (Or.inr ENNReal.coe_ne_top) (a := (r.toNNReal : ℝ≥0∞))
    refine h0.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with R hR
    simp [discSum, hR]

/-- In a family of discs of zero linear density, `s_k ≤ (|c_k| + 1)/4` once `|c_k|` is large. -/
theorem exists_coe_le_of_tendsto_discSum {κ : Type*} {c : κ → ℂ} {s : κ → ℝ≥0}
    (hs : Tendsto (fun R : ℝ ↦ discSum c s R / ENNReal.ofReal R) atTop (𝓝 0)) :
    ∃ T₀ : ℝ, ∀ k, T₀ ≤ ‖c k‖ → (s k : ℝ) ≤ (‖c k‖ + 1) / 4 := by
  have h4 : (0 : ℝ≥0∞) < ENNReal.ofReal (1 / 4) := by simp
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.1
    ((hs.eventually (gt_mem_nhds h4)).and (eventually_gt_atTop 0))
  refine ⟨T₀, fun k hk ↦ ?_⟩
  obtain ⟨hlt, hpos⟩ := hT₀ (‖c k‖ + 1) (by linarith)
  rw [ENNReal.div_lt_iff (Or.inl (by simpa using hpos)) (Or.inl ENNReal.ofReal_ne_top),
    ← ENNReal.ofReal_mul (by norm_num)] at hlt
  have hle : (s k : ℝ≥0∞) ≤ discSum c s (‖c k‖ + 1) := by
    refine le_trans ?_ (le_tsum _ k)
    simp
  have := (hle.trans hlt.le)
  rw [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_le_ofReal_iff (by positivity)] at this
  linarith

/-- **The moduli of a `C₀`-set have zero relative linear measure**: if `E` is a `C₀`-set, then
`|{|z| : z ∈ E} ∩ [0, R]| = o(R)`. In particular `E` misses the circle `|z| = r` for all `r`
outside a set of zero relative linear measure (Levin, Ch. II §1). -/
theorem _root_.K3Atoms.DetTwoRay.IsC0Set.tendsto_volume_norm_image {E : Set ℂ} (hE : IsC0Set E) :
    Tendsto (fun R : ℝ ↦ volume ((fun z : ℂ ↦ ‖z‖) '' E ∩ Icc 0 R) / ENNReal.ofReal R) atTop
      (𝓝 0) := by
  obtain ⟨c, s, hc, hs⟩ := hE
  change Tendsto (fun R : ℝ ↦ discSum c s R / ENNReal.ofReal R) atTop (𝓝 0) at hs
  obtain ⟨T₀, hT₀⟩ := exists_coe_le_of_tendsto_discSum hs
  have h2 : Tendsto (fun R : ℝ ↦ 4 * (discSum c s (2 * R) / ENNReal.ofReal (2 * R))) atTop
      (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul (hs.comp (tendsto_id.const_mul_atTop two_pos))
      (Or.inr (by norm_num : (4 : ℝ≥0∞) ≠ ⊤))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2
    (Eventually.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop T₀] with R hR1 hRT
  -- the moduli lie in the intervals `(|c_k| − s_k, |c_k| + s_k)` with `|c_k| < 2R`
  set I : ℕ → Set ℝ := fun k ↦
    if ‖c k‖ < 2 * R then Ioo (‖c k‖ - s k) (‖c k‖ + s k) else ∅ with hI
  have hsub : (fun z : ℂ ↦ ‖z‖) '' E ∩ Icc 0 R ⊆ ⋃ k, I k := by
    rintro x ⟨⟨z, hzE, rfl⟩, -, hzR⟩
    obtain ⟨k, hk⟩ := mem_iUnion.1 (hc hzE)
    have hd : |‖z‖ - ‖c k‖| < s k :=
      (abs_norm_sub_norm_le z (c k)).trans_lt (by simpa [dist_eq_norm] using hk)
    have hck : ‖c k‖ < 2 * R := by
      by_contra hck
      push Not at hck
      have := hT₀ k (by linarith)
      rw [abs_lt] at hd
      linarith
    refine mem_iUnion.2 ⟨k, ?_⟩
    simp only [hI, hck, ↓reduceIte, mem_Ioo]
    rw [abs_lt] at hd
    constructor <;> linarith
  have hvol : volume ((fun z : ℂ ↦ ‖z‖) '' E ∩ Icc 0 R) ≤ 2 * discSum c s (2 * R) := by
    refine (measure_mono hsub).trans ((measure_iUnion_le _).trans ?_)
    rw [discSum, ← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun k ↦ ?_
    simp only [hI]
    split_ifs
    · rw [Real.volume_Ioo, show ‖c k‖ + s k - (‖c k‖ - s k) = 2 * s k by ring,
        ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_coe_nnreal]
      simp
    · simp
  have hR0 : (0 : ℝ) < R := by linarith
  calc volume ((fun z : ℂ ↦ ‖z‖) '' E ∩ Icc 0 R) / ENNReal.ofReal R
      ≤ 2 * discSum c s (2 * R) / ENNReal.ofReal R := by gcongr
    _ = 4 * (discSum c s (2 * R) / ENNReal.ofReal (2 * R)) := by
      rw [ENNReal.ofReal_mul (by norm_num), ← mul_div_assoc, ENNReal.ofReal_ofNat,
        show (4 : ℝ≥0∞) = 2 * 2 by norm_num, mul_assoc,
        ENNReal.mul_div_mul_left _ _ (by norm_num) (by norm_num)]

/-- A `C₀`-set meets each ray `arg z = θ` in a set of zero relative linear measure. -/
theorem _root_.K3Atoms.DetTwoRay.IsC0Set.tendsto_volume_ray {E : Set ℂ} (hE : IsC0Set E) (θ : ℝ) :
    Tendsto (fun R : ℝ ↦ volume ({r : ℝ | 0 ≤ r ∧ (r * Complex.exp (θ * Complex.I)) ∈ E} ∩
      Icc 0 R) / ENNReal.ofReal R) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    hE.tendsto_volume_norm_image (fun _ ↦ zero_le) fun R ↦ ?_
  refine ENNReal.div_le_div_right (measure_mono fun r hr ↦ ?_) _
  obtain ⟨⟨hr0, hrE⟩, hrR⟩ := hr
  refine ⟨⟨_, hrE, ?_⟩, hrR⟩
  simp [Complex.norm_exp_ofReal_mul_I, abs_of_nonneg hr0]

/-- **Circles avoiding a `C₀`-set**: for every `ε > 0` and all large `R` there is a radius
`r ∈ [R, (1 + ε) R]` such that the circle `|z| = r` does not meet the `C₀`-set `E`. -/
theorem _root_.K3Atoms.DetTwoRay.IsC0Set.eventually_exists_radius {E : Set ℂ} (hE : IsC0Set E)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ R in atTop, ∃ r ∈ Icc R ((1 + ε) * R), ∀ z ∈ E, ‖z‖ ≠ r := by
  have hδ : (0 : ℝ≥0∞) < ENNReal.ofReal (ε / (1 + ε)) := by
    simp only [ENNReal.ofReal_pos]; positivity
  have h := (hE.tendsto_volume_norm_image.comp
    (tendsto_id.const_mul_atTop (by linarith : (0 : ℝ) < 1 + ε))).eventually (gt_mem_nhds hδ)
  filter_upwards [h, eventually_gt_atTop 0] with R hR hR0
  simp only [Function.comp_apply, id] at hR
  by_contra hno
  push Not at hno
  have hsub : Icc R ((1 + ε) * R) ⊆ (fun z : ℂ ↦ ‖z‖) '' E ∩ Icc 0 ((1 + ε) * R) := by
    intro r hr
    obtain ⟨z, hzE, hz⟩ := hno r hr
    exact ⟨⟨z, hzE, hz⟩, ⟨hR0.le.trans hr.1, hr.2⟩⟩
  have hpos : (0 : ℝ) < (1 + ε) * R := by positivity
  rw [ENNReal.div_lt_iff (Or.inl (by simpa using hpos)) (Or.inl ENNReal.ofReal_ne_top),
    ← ENNReal.ofReal_mul (by positivity)] at hR
  have h1 := (measure_mono hsub).trans_lt hR
  rw [Real.volume_Icc, show (1 + ε) * R - R = ε / (1 + ε) * ((1 + ε) * R) by
    field_simp; ring] at h1
  exact lt_irrefl _ h1

/-- A dyadic-partial-sum bound: if `σ_j ≥ 0` and `σ_j / 2^j → 0`, then for every `ε > 0` there is
`C` with `∑_{j < N} σ_j ≤ C + ε 2^N` for all `N`. -/
theorem exists_sum_range_le_of_tendsto {σ : ℕ → ℝ} (hσ0 : ∀ j, 0 ≤ σ j)
    (hσ : Tendsto (fun j ↦ σ j / 2 ^ j) atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    ∃ C, ∀ N, ∑ j ∈ Finset.range N, σ j ≤ C + ε * 2 ^ N := by
  obtain ⟨j₀, hj₀⟩ := eventually_atTop.1 (hσ.eventually (gt_mem_nhds hε))
  refine ⟨∑ j ∈ Finset.range j₀, σ j, fun N ↦ ?_⟩
  induction N with
  | zero => simpa using add_nonneg (Finset.sum_nonneg fun j _ ↦ hσ0 j) hε.le
  | succ N ih =>
    rcases lt_or_ge N j₀ with hN | hN
    · have : ∑ j ∈ Finset.range (N + 1), σ j ≤ ∑ j ∈ Finset.range j₀, σ j :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 hN)
          fun j _ _ ↦ hσ0 j
      linarith [show (0 : ℝ) ≤ ε * 2 ^ (N + 1) by positivity]
    · have h := hj₀ N hN
      rw [div_lt_iff₀ (by positivity)] at h
      rw [Finset.sum_range_succ, pow_succ]
      linarith

/-- **`C₀`-sets from dyadic families of discs**: if the `j`-th finite family `D j` of closed discs
(positive radii) has centers with `2^j ≤ A |c|` and radii summing to `o(2^j)`, then any set
covered by all these discs is a `C₀`-set. This is how Levin assembles the exceptional set from
Boutroux–Cartan discs over the annuli `2^j ≤ |z| < 2^{j+1}`. -/
theorem isC0Set_of_dyadic {E : Set ℂ} (D : ℕ → List (ℂ × ℝ)) {A : ℝ} (hA : 0 < A)
    (hpos : ∀ j, ∀ p ∈ D j, 0 < p.2) (hE : E ⊆ ⋃ j, ⋃ p ∈ D j, closedBall p.1 p.2)
    (hcen : ∀ j, ∀ p ∈ D j, 2 ^ j ≤ A * ‖p.1‖)
    (hsum : Tendsto (fun j ↦ ((D j).map Prod.snd).sum / 2 ^ j) atTop (𝓝 0)) : IsC0Set E := by
  classical
  set σ : ℕ → ℝ := fun j ↦ ((D j).map Prod.snd).sum with hσ
  have hσ0 : ∀ j, 0 ≤ σ j := fun j ↦ List.sum_nonneg fun x hx ↦ by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
    exact (hpos j p hp).le
  let κ := Σ j : ℕ, Fin (D j).length
  let c : κ → ℂ := fun q ↦ ((D q.1)[q.2.val]).1
  let s : κ → ℝ≥0 := fun q ↦ (2 * ((D q.1)[q.2.val]).2).toNNReal
  refine isC0Set_of_countable c s (fun z hz ↦ ?_) ?_
  · obtain ⟨j, hj⟩ := mem_iUnion.1 (hE hz)
    obtain ⟨p, hp, hzp⟩ := mem_iUnion₂.1 hj
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hp
    refine mem_iUnion.2 ⟨⟨j, ⟨i, hi⟩⟩, ?_⟩
    have h0 := hpos j _ hp
    simp only [c, s, Real.coe_toNNReal _ (by linarith : (0 : ℝ) ≤ 2 * (D j)[i].2)]
    exact closedBall_subset_ball (by linarith) hzp
  -- the bound `∑_{|c| < R} s ≤ 2 ∑_{j < N} σ_j` with `A R < 2^N ≤ 2 A R`
  have hbound : ∀ R : ℝ, 1 ≤ A * R → ∃ N : ℕ, (2 : ℝ) ^ N ≤ 2 * (A * R) ∧
      discSum c s R ≤ ENNReal.ofReal (2 * ∑ j ∈ Finset.range N, σ j) := by
    intro R hR
    obtain ⟨n, hn1, hn2⟩ := exists_nat_pow_near hR (by norm_num : (1 : ℝ) < 2)
    refine ⟨n + 1, by rw [pow_succ]; linarith, ?_⟩
    rw [discSum, tsum_sigma', tsum_eq_sum (s := Finset.range (n + 1)), Finset.mul_sum,
      ENNReal.ofReal_sum_of_nonneg fun j _ ↦ by linarith [hσ0 j]]
    · refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [tsum_fintype]
      calc ∑ i : Fin (D j).length, (if ‖c ⟨j, i⟩‖ < R then (s ⟨j, i⟩ : ℝ≥0∞) else 0)
          ≤ ∑ i : Fin (D j).length, ENNReal.ofReal (2 * ((D j)[i.val]).2) :=
            Finset.sum_le_sum fun i _ ↦ by split_ifs <;> simp [s, ENNReal.ofReal]
        _ = ENNReal.ofReal (2 * σ j) := by
            rw [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ by
              linarith [hpos j _ (List.getElem_mem (l := D j) i.isLt)]]
            congr 1
            rw [Fin.sum_univ_fun_getElem (D j) (fun p ↦ 2 * p.2), List.sum_map_mul_left]
    · intro j hj
      rw [Finset.mem_range, not_lt] at hj
      refine tsum_eq_zero_iff.2 fun i ↦ ite_eq_right_iff.2 fun hlt ↦ False.elim ?_
      have h1 := hcen j _ (List.getElem_mem (l := D j) i.isLt)
      have h2 : (2 : ℝ) ^ (n + 1) ≤ 2 ^ j := pow_le_pow_right₀ (by norm_num) hj
      have h3 : A * ‖c ⟨j, i⟩‖ < A * R := mul_lt_mul_of_pos_left hlt hA
      simp only [c] at h3
      linarith
  rw [ENNReal.tendsto_nhds_zero]
  intro ε' hε'
  -- a real `η > 0` with `ofReal η ≤ ε'`
  obtain ⟨η, hη, hηε⟩ : ∃ η : ℝ, 0 < η ∧ ENNReal.ofReal η ≤ ε' := by
    rcases eq_or_ne ε' ⊤ with h | h
    · exact ⟨1, one_pos, by simp [h]⟩
    · exact ⟨ε'.toReal, ENNReal.toReal_pos hε'.ne' h, by rw [ENNReal.ofReal_toReal h]⟩
  obtain ⟨C, hC⟩ := exists_sum_range_le_of_tendsto hσ0 hsum (ε := η / (8 * A)) (by positivity)
  filter_upwards [eventually_ge_atTop (1 / A), eventually_ge_atTop (4 * C / η + 1)] with R hRA hRC
  have hAR : 1 ≤ A * R := by rwa [div_le_iff₀' hA] at hRA
  have hR0 : 0 < R := by
    have : 0 < A * R := by linarith
    exact pos_of_mul_pos_right this hA.le
  obtain ⟨N, hN, hdisc⟩ := hbound R hAR
  refine le_trans ?_ hηε
  rw [ENNReal.div_le_iff (by simpa using hR0) ENNReal.ofReal_ne_top,
    ← ENNReal.ofReal_mul hη.le]
  refine hdisc.trans (ENNReal.ofReal_le_ofReal ?_)
  have h1 := hC N
  have h2 : η / (8 * A) * 2 ^ N ≤ η / (8 * A) * (2 * (A * R)) := by gcongr
  have h3 : η / (8 * A) * (2 * (A * R)) = η * R / 4 := by field_simp; ring
  have h4 : C ≤ η * R / 4 := by
    have : 4 * C / η < R := by linarith
    rw [div_lt_iff₀ hη] at this
    linarith
  nlinarith

/-! ### Diagonal unions: `C₀`-sets from exceptional sets of small density -/

/-- `B` is covered by countably many discs of upper linear density at most `d`:
`∑_{|c_k| < R} s_k ≤ d R` for all large `R`. Boutroux–Cartan discs over dyadic annuli with a fixed
ratio `H / R = σ` give such sets with `d = O(σ)`. -/
def HasDiscDensityLE (B : Set ℂ) (d : ℝ) : Prop :=
  ∃ (c : ℕ → ℂ) (s : ℕ → ℝ≥0), B ⊆ ⋃ k, ball (c k) (s k) ∧
    ∀ᶠ R in atTop, discSum c s R ≤ ENNReal.ofReal (d * R)

/-- A single radius is at most the weighted count of the discs centered in `|c| < R`. -/
theorem coe_le_of_discSum_le {κ : Type*} {c : κ → ℂ} {s : κ → ℝ≥0} {R x : ℝ} (hx : 0 ≤ x)
    (h : discSum c s R ≤ ENNReal.ofReal x) {k : κ} (hk : ‖c k‖ < R) : (s k : ℝ) ≤ x := by
  have h1 : (s k : ℝ≥0∞) ≤ discSum c s R := le_trans (by simp [hk]) (le_tsum _ k)
  have := h1.trans h
  rwa [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_le_ofReal_iff hx] at this

/-- For a monotone unbounded sequence `T`, every `x ≥ T m₀` lies in a shell
`T m ≤ x < T (m + 1)` with `m ≥ m₀`. -/
theorem exists_shell {T : ℕ → ℝ} (hT : Monotone T) (hTt : Tendsto T atTop atTop) {m₀ : ℕ}
    {x : ℝ} (hx : T m₀ ≤ x) : ∃ m, m₀ ≤ m ∧ T m ≤ x ∧ x < T (m + 1) := by
  classical
  have hex : ∃ m, x < T (m + 1) := by
    obtain ⟨m, hm⟩ := (hTt.eventually (eventually_gt_atTop x)).exists_forall_of_atTop
    exact ⟨m, hm (m + 1) (Nat.le_succ m)⟩
  refine ⟨Nat.find hex, ?_, ?_, Nat.find_spec hex⟩
  · by_contra h
    push Not at h
    exact absurd ((hT (Nat.succ_le_of_lt h)).trans hx) (not_le.2 (Nat.find_spec hex))
  · rcases hm : Nat.find hex with _ | m
    · exact (hT (Nat.zero_le m₀)).trans hx
    · have := Nat.find_min hex (show m < Nat.find hex by omega)
      exact not_lt.1 this

/-- A geometric sequence bound: if `2 T m ≤ T (m + 1)`, then `∑_{m < N} T (m + 1) ≤ 2 T N`. -/
theorem sum_range_succ_le_two_mul {T : ℕ → ℝ} (hT : ∀ m, 2 * T m ≤ T (m + 1)) (hT0 : 0 ≤ T 0)
    (N : ℕ) : ∑ m ∈ Finset.range N, T (m + 1) ≤ 2 * T N := by
  induction N with
  | zero => simpa using hT0
  | succ N ih =>
    rw [Finset.sum_range_succ]
    linarith [hT N]

/-- The core of `exists_isC0Set_diagonal`, for densities `d m < 1/4`. -/
theorem exists_isC0Set_diagonal_aux {G : ℕ → Set ℂ} (hG : Antitone G) {B : ℕ → Set ℂ}
    {d : ℕ → ℝ} (hd0 : ∀ m, 0 ≤ d m) (hd4 : ∀ m, d m < 1 / 4) (hd : Tendsto d atTop (𝓝 0))
    (hB : ∀ m, HasDiscDensityLE (B m) (d m))
    (hBG : ∀ m, ∃ T, ∀ z : ℂ, T ≤ ‖z‖ → z ∉ B m → z ∈ G m) :
    ∃ E, IsC0Set E ∧ ∀ m, ∃ T, ∀ z : ℂ, T ≤ ‖z‖ → z ∉ E → z ∈ G m := by
  classical
  choose c s hcov hev using hB
  choose Tg hTg using hBG
  have hU : ∀ m, ∃ U : ℝ, 1 ≤ U ∧ Tg m ≤ U ∧
      ∀ R, U ≤ R → discSum (c m) (s m) R ≤ ENNReal.ofReal (d m * R) := by
    intro m
    obtain ⟨R', hR'⟩ := eventually_atTop.1 (hev m)
    exact ⟨max (max 1 (Tg m)) R', (le_max_left _ _).trans (le_max_left _ _),
      (le_max_right _ _).trans (le_max_left _ _), fun R hR ↦ hR' R ((le_max_right _ _).trans hR)⟩
  choose U hU1 hUg hU using hU
  -- the radii of the shells
  let T : ℕ → ℝ := fun m ↦ Nat.rec (2 * U 0) (fun m Tm ↦ max ((m + 2) * Tm) (2 * U (m + 1))) m
  have hT0 : T 0 = 2 * U 0 := rfl
  have hTs : ∀ m, T (m + 1) = max ((m + 2) * T m) (2 * U (m + 1)) := fun m ↦ rfl
  have hTU : ∀ m, 2 * U m ≤ T m := by
    intro m; cases m with
    | zero => exact le_of_eq hT0.symm
    | succ m => rw [hTs]; exact le_max_right _ _
  have hTpos : ∀ m, 2 ≤ T m := fun m ↦ by linarith [hTU m, hU1 m]
  have hTmul : ∀ m : ℕ, ((m : ℝ) + 2) * T m ≤ T (m + 1) := fun m ↦ by
    rw [hTs]; exact le_max_left _ _
  have hT2 : ∀ m, 2 * T m ≤ T (m + 1) := fun m ↦ by
    have := hTmul m
    nlinarith [hTpos m, (Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  have hTmono : Monotone T := monotone_nat_of_le_succ fun m ↦ by linarith [hT2 m, hTpos m]
  have hTtop : Tendsto T atTop atTop := by
    refine tendsto_atTop_mono (fun m ↦ ?_) tendsto_natCast_atTop_atTop
    induction m with
    | zero => simpa using (hTpos 0).trans' (by norm_num)
    | succ m ih => push_cast; linarith [hT2 m, hTpos m]
  clear_value T
  -- the selected discs: those of family `m` with centers in `[T m / 2, 2 T (m + 1))`
  let cc : ℕ × ℕ → ℂ := fun p ↦ c p.1 p.2
  let ss : ℕ × ℕ → ℝ≥0 := fun p ↦
    if T p.1 / 2 ≤ ‖c p.1 p.2‖ ∧ ‖c p.1 p.2‖ < 2 * T (p.1 + 1) then s p.1 p.2 else 0
  refine ⟨⋃ p, ball (cc p) (ss p), ?_, fun m₀ ↦ ⟨T m₀, fun z hz hzE ↦ ?_⟩⟩
  · refine isC0Set_of_countable cc ss subset_rfl ?_
    rw [ENNReal.tendsto_nhds_zero]
    intro ε' hε'
    obtain ⟨η, hη, hηε⟩ : ∃ η : ℝ, 0 < η ∧ ENNReal.ofReal η ≤ ε' := by
      rcases eq_or_ne ε' ⊤ with h | h
      · exact ⟨1, one_pos, by simp [h]⟩
      · exact ⟨ε'.toReal, ENNReal.toReal_pos hε'.ne' h, by rw [ENNReal.ofReal_toReal h]⟩
    obtain ⟨M₁, hM₁⟩ := eventually_atTop.1 (hd.eventually (gt_mem_nhds (by positivity :
      (0 : ℝ) < η / 8)))
    obtain ⟨M₂, hM₂⟩ := exists_nat_gt (8 / η)
    filter_upwards [eventually_ge_atTop (T (M₁ + M₂ + 1) / 2)] with R hR
    have hR' : T (M₁ + M₂ + 1) ≤ 2 * R := by linarith
    obtain ⟨M, hMge, hTM, hTM1⟩ := exists_shell hTmono hTtop hR'
    obtain ⟨N, rfl⟩ : ∃ N, M = N + 1 := ⟨M - 1, by omega⟩
    have hR0 : 0 < R := by linarith [hTpos (N + 1)]
    -- the bound on each family
    have hfam : ∀ m, (∑' k, if ‖cc (m, k)‖ < R then (ss (m, k) : ℝ≥0∞) else 0) ≤
        (if m < N then ENNReal.ofReal (T (m + 1) / 2) else 0) +
        (if N ≤ m ∧ m ≤ N + 1 then ENNReal.ofReal (η / 8 * R) else 0) := by
      intro m
      rcases lt_or_ge m N with hmN | hmN
      · -- centers below `2 T (m + 1)`
        rw [ite_eq_left hmN]
        refine le_add_right ((tsum_le_tsum fun k ↦ ?_).trans
          ((hU m (2 * T (m + 1)) ?_).trans (ENNReal.ofReal_le_ofReal ?_)))
        · show _ ≤ if ‖c m k‖ < 2 * T (m + 1) then (s m k : ℝ≥0∞) else 0
          by_cases h1 : ‖c m k‖ < R <;> by_cases h2 : ‖c m k‖ < 2 * T (m + 1) <;>
            simp [cc, ss, h1, h2]
          split_ifs <;> simp
        · linarith [hTU m, hTmono (Nat.le_succ m), hTpos m]
        · nlinarith [hd4 m, hd0 m, hTpos (m + 1)]
      · rcases le_or_gt m (N + 1) with hmN1 | hmN1
        · rw [ite_eq_right (not_lt.2 hmN), ite_eq_left ⟨hmN, hmN1⟩, zero_add]
          have hUR : U m ≤ R := by
            linarith [hTU m, hTmono hmN1, hTpos m, hU1 m]
          refine (tsum_le_tsum fun k ↦ ?_).trans
            ((hU m R hUR).trans (ENNReal.ofReal_le_ofReal ?_))
          · show _ ≤ if ‖c m k‖ < R then (s m k : ℝ≥0∞) else 0
            by_cases h1 : ‖c m k‖ < R
            · simp only [cc, ss, h1, ite_true]
              split_ifs <;> simp
            · simp [cc, h1]
          · have : d m < η / 8 := hM₁ m (by omega)
            nlinarith
        · -- no selected disc of family `m` has its center below `R`
          rw [ite_eq_right (not_lt.2 hmN), ite_eq_right (by omega), add_zero]
          refine le_of_eq (tsum_eq_zero_iff.2 fun k ↦ ?_)
          by_cases h1 : ‖c m k‖ < R
          · have : T (N + 1 + 1) ≤ T m := hTmono hmN1
            have : ¬ (T m / 2 ≤ ‖c m k‖) := by intro h; linarith
            simp [cc, ss, h1, this]
          · simp [cc, h1]
    change discSum cc ss R / ENNReal.ofReal R ≤ ε'
    refine le_trans ?_ hηε
    rw [ENNReal.div_le_iff (by simpa using hR0) ENNReal.ofReal_ne_top,
      ← ENNReal.ofReal_mul hη.le]
    rw [discSum, tsum_prod (f := fun m k ↦ if ‖cc (m, k)‖ < R then (ss (m, k) : ℝ≥0∞) else 0)]
    refine (tsum_le_tsum hfam).trans ?_
    have hX : 0 ≤ ∑ m ∈ Finset.range N, T (m + 1) / 2 :=
      Finset.sum_nonneg fun m _ ↦ by linarith [hTpos (m + 1)]
    have hY : 0 ≤ η / 8 * R := by positivity
    rw [tsum_add, tsum_eq_sum (s := Finset.range N), tsum_eq_sum (s := {N, N + 1}),
      Finset.sum_pair (by omega)]
    · simp only [le_refl, show N ≤ N + 1 by omega, and_self, ite_true]
      rw [Finset.sum_congr rfl fun m hm ↦ ite_eq_left (Finset.mem_range.1 hm),
        ← ENNReal.ofReal_sum_of_nonneg fun m _ ↦ by linarith [hTpos (m + 1)],
        ← ENNReal.ofReal_add hY hY, ← ENNReal.ofReal_add hX (add_nonneg hY hY)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hsum := sum_range_succ_le_two_mul hT2 (by linarith [hTpos 0]) N
      rw [← Finset.sum_div]
      have h1 := hTmul N
      have hM : (M₂ : ℝ) ≤ N + 1 := by exact_mod_cast (show M₂ ≤ N + 1 by omega)
      have hM2 : 8 / η < N + 1 := hM₂.trans_le hM
      rw [div_lt_iff₀ hη] at hM2
      -- `∑ T (m+1) / 2 ≤ T N ≤ T (N+1) / (N+2) ≤ 2R / (N+2) < η R / 4`
      have hTN : T N * (N + 2) ≤ 2 * R := by nlinarith
      nlinarith [hTpos N]
    · intro m hm
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rw [ite_eq_right (by omega)]
    · intro m hm
      rw [Finset.mem_range, not_lt] at hm
      rw [ite_eq_right (by omega)]
  · -- outside the selected discs, in the shell `T m ≤ |z| < T (m + 1)`, `z ∉ B m`
    obtain ⟨m, hm₀, hTm, hTm1⟩ := exists_shell hTmono hTtop hz
    refine hG hm₀ (hTg m z ((hUg m).trans (by linarith [hTU m, hU1 m])) fun hzB ↦ hzE ?_)
    obtain ⟨k, hk⟩ := mem_iUnion.1 (hcov m hzB)
    have hzk : ‖z‖ - ‖c m k‖ < s m k := by
      have := (norm_sub_norm_le z (c m k)).trans_lt (by simpa [dist_eq_norm] using hk)
      exact this
    have hzk' : ‖c m k‖ - ‖z‖ < s m k := by
      have := (norm_sub_norm_le (c m k) z).trans_lt
        (by simpa [dist_eq_norm, norm_sub_rev] using hk)
      exact this
    have hlo : T m / 2 ≤ ‖c m k‖ := by
      by_contra h
      push Not at h
      have := coe_le_of_discSum_le (by nlinarith [hd0 m, hTpos m])
        (hU m (T m / 2) (by linarith [hTU m])) h
      nlinarith [hd4 m, hTpos m]
    have hhi : ‖c m k‖ < 2 * T (m + 1) := by
      by_contra h
      push Not at h
      have hc0 : 0 < ‖c m k‖ := by linarith [hTpos (m + 1)]
      have := coe_le_of_discSum_le (by nlinarith [hd0 m])
        (hU m (2 * ‖c m k‖) (by linarith [hTU m, hTmono (Nat.le_succ m), hTpos m]))
        (by linarith : ‖c m k‖ < 2 * ‖c m k‖)
      nlinarith [hd4 m]
    refine mem_iUnion.2 ⟨(m, k), ?_⟩
    simp only [cc, ss, hlo, hhi, and_self, ite_true]
    exact hk

/-- **Diagonal unions of exceptional sets**: if for every `m` the property `G m` holds at large
`|z|` outside a set `B m` of disc density at most `d m`, with `d m → 0` and `G` decreasing, then
a single `C₀`-set `E` serves every `m`: `G m` holds at large `|z|` outside `E`. -/
theorem exists_isC0Set_diagonal {G : ℕ → Set ℂ} (hG : Antitone G) {B : ℕ → Set ℂ}
    {d : ℕ → ℝ} (hd0 : ∀ m, 0 ≤ d m) (hd : Tendsto d atTop (𝓝 0))
    (hB : ∀ m, HasDiscDensityLE (B m) (d m))
    (hBG : ∀ m, ∃ T, ∀ z : ℂ, T ≤ ‖z‖ → z ∉ B m → z ∈ G m) :
    ∃ E, IsC0Set E ∧ ∀ m, ∃ T, ∀ z : ℂ, T ≤ ‖z‖ → z ∉ E → z ∈ G m := by
  obtain ⟨m₁, hm₁⟩ := eventually_atTop.1
    (hd.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)))
  obtain ⟨E, hE, hEG⟩ := exists_isC0Set_diagonal_aux (G := fun m ↦ G (m + m₁))
    (fun a b hab ↦ hG (by omega)) (d := fun m ↦ d (m + m₁)) (fun m ↦ hd0 _)
    (fun m ↦ hm₁ _ (by omega)) (hd.comp (tendsto_add_atTop_nat m₁)) (fun m ↦ hB _)
    (fun m ↦ hBG _)
  exact ⟨E, hE, fun m ↦ (hEG m).imp fun T hT z hz hzE ↦ hG (by omega) (hT z hz hzE)⟩

/-- **One `C₀`-set for all accuracies**: if a property `p ε z`, monotone in `ε`, holds for every
`ε > 0` at large `|z|` outside a set of disc density at most `ε`, then one `C₀`-set `E` serves
every `ε > 0`. This reduces estimates of completely regular growth (exceptional `C₀`-set chosen
before `ε`) to estimates outside sets of small density, such as Boutroux–Cartan discs with a
fixed ratio `H / R`. -/
theorem exists_isC0Set_of_forall_hasDiscDensityLE {p : ℝ → ℂ → Prop}
    (hp : ∀ ⦃ε ε' : ℝ⦄, ε ≤ ε' → ∀ z, p ε z → p ε' z)
    (h : ∀ ε > 0, ∃ B, HasDiscDensityLE B ε ∧ ∃ R₀, ∀ z : ℂ, R₀ ≤ ‖z‖ → z ∉ B → p ε z) :
    ∃ E, IsC0Set E ∧ ∀ ε > 0, ∃ R₀, ∀ z : ℂ, R₀ ≤ ‖z‖ → z ∉ E → p ε z := by
  choose B hB R₀ hR₀ using h
  obtain ⟨E, hE, hEG⟩ := exists_isC0Set_diagonal (G := fun m ↦ {z | p (1 / ((m : ℝ) + 1)) z})
    (fun a b hab z hz ↦ hp (by gcongr) z hz)
    (B := fun m ↦ B (1 / ((m : ℝ) + 1)) (by positivity))
    (d := fun m ↦ 1 / ((m : ℝ) + 1)) (fun m ↦ by positivity)
    tendsto_one_div_add_atTop_nhds_zero_nat (fun m ↦ hB _ _)
    (fun m ↦ ⟨R₀ _ _, fun z hz hzB ↦ hR₀ _ _ z hz hzB⟩)
  refine ⟨E, hE, fun ε hε ↦ ?_⟩
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
  obtain ⟨T, hT⟩ := hEG m
  exact ⟨T, fun z hz hzE ↦ hp hm.le z (hT z hz hzE)⟩

end C0Set

/-! ### Reduction of the near-ray statement to exceptional sets of small density -/

section SingleRayNear

open K3Atoms.DetTwoRay Complex

/-- **The near-ray statement from exceptional sets of small density**: to prove
`K3Atoms.LevinNear.single_ray_near` (one `C₀`-set for all `ε`) for the genus-one
ray product, it suffices to prove, for each `ε > 0`, the estimate near the zero ray outside a
set of disc density at most `ε` (`HasDiscDensityLE`), which may depend on `ε`. Off the zero ray
the proved single-ray theorem (`K3Atoms.LevinSingleRay`) is used; the exceptional sets are
merged by `exists_isC0Set_of_forall_hasDiscDensityLE`. The conclusion holds at all angles.

v3: lem:det-tworay, l. 5470; l. 5493–5499 -/
theorem exists_isC0Set_rayProduct_of_hasDiscDensityLE {ρ c : ℝ} {t : ℕ → ℝ} (hρ1 : 1 < ρ)
    (hρ2 : ρ < 2) (h : RegularDensity ρ c t) (ψ : ℝ)
    (hnear : ∀ ε > 0, ∃ B, HasDiscDensityLE B ε ∧ ∃ δ > 0, ∃ R₀, ∀ z : ℂ, R₀ ≤ ‖z‖ → z ∉ B →
      |Real.sin ((arg z - ψ) / 2)| < δ → rayProduct t ψ z ≠ 0 ∧
        |Real.log ‖rayProduct t ψ z‖ / ‖z‖ ^ ρ - rayIndicator ρ c ψ (arg z)| < ε) :
    ∃ E, IsC0Set E ∧ ∀ ε > 0, ∃ R₀, ∀ z : ℂ, R₀ ≤ ‖z‖ → z ∉ E → rayProduct t ψ z ≠ 0 ∧
      |Real.log ‖rayProduct t ψ z‖ / ‖z‖ ^ ρ - rayIndicator ρ c ψ (arg z)| < ε := by
  have hρ0 : 0 < ρ := by linarith
  refine exists_isC0Set_of_forall_hasDiscDensityLE
    (p := fun ε z ↦ rayProduct t ψ z ≠ 0 ∧
      |Real.log ‖rayProduct t ψ z‖ / ‖z‖ ^ ρ - rayIndicator ρ c ψ (arg z)| < ε)
    (fun ε ε' hεε' z hz ↦ ⟨hz.1, hz.2.trans_le hεε'⟩) fun ε hε ↦ ?_
  obtain ⟨B, hB, δ, hδ, R₀, hR₀⟩ := hnear ε hε
  obtain ⟨R₁, hR₁⟩ := eventually_atTop.1 (Metric.tendstoUniformlyOn_iff.1
    (LevinSingleRay.tendstoUniformlyOn_log_norm_rayProduct h hρ1 hρ2 ψ hδ) ε hε)
  refine ⟨B, hB, max R₀ R₁, fun z hz hzB ↦ ?_⟩
  by_cases hs : |Real.sin ((arg z - ψ) / 2)| < δ
  · exact hR₀ z ((le_max_left _ _).trans hz) hzB hs
  · push Not at hs
    have hne := LevinSingleRay.rayProduct_ne_zero h hρ0 hρ2 (abs_pos.1 (hδ.trans_le hs))
      (norm_nonneg z)
    have hd := hR₁ ‖z‖ ((le_max_right _ _).trans hz) (arg z) hs
    rw [Complex.norm_mul_exp_arg_mul_I] at hne hd
    rw [Real.dist_eq, abs_sub_comm] at hd
    exact ⟨hne, hd⟩

/-- **The near-ray statement from exceptional sets of small density**: the statement of
`K3Atoms.LevinNear.single_ray_near` for given `ρ, c, t, ψ` follows from the
`ε`-wise estimate near the zero ray outside sets of disc density at most `ε`.

v3: lem:det-tworay, l. 5470; l. 5493–5499 -/
theorem single_ray_near_of_hasDiscDensityLE {ρ c : ℝ} {t : ℕ → ℝ} (hρ1 : 1 < ρ)
    (hρ2 : ρ < 2) (h : RegularDensity ρ c t) (ψ : ℝ)
    (hnear : ∀ ε > 0, ∃ B, HasDiscDensityLE B ε ∧ ∃ δ > 0, ∃ R₀, ∀ z : ℂ, R₀ ≤ ‖z‖ → z ∉ B →
      |Real.sin ((arg z - ψ) / 2)| < δ → rayProduct t ψ z ≠ 0 ∧
        |Real.log ‖rayProduct t ψ z‖ / ‖z‖ ^ ρ - rayIndicator ρ c ψ (arg z)| < ε) :
    ∃ E, IsC0Set E ∧ ∀ ε > 0, ∃ δ > 0, ∃ R₀, ∀ z : ℂ, R₀ ≤ ‖z‖ → z ∉ E →
      |Real.sin ((arg z - ψ) / 2)| < δ → rayProduct t ψ z ≠ 0 ∧
        |Real.log ‖rayProduct t ψ z‖ / ‖z‖ ^ ρ - rayIndicator ρ c ψ (arg z)| < ε := by
  obtain ⟨E, hE, hEε⟩ := exists_isC0Set_rayProduct_of_hasDiscDensityLE hρ1 hρ2 h ψ hnear
  refine ⟨E, hE, fun ε hε ↦ ?_⟩
  obtain ⟨R₀, hR₀⟩ := hEε ε hε
  exact ⟨1, one_pos, R₀, fun z hz hzE _ ↦ hR₀ z hz hzE⟩

end SingleRayNear

end K3Atoms.LevinCartan
