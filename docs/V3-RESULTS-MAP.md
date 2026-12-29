# K3Atoms ↔ arXiv:2608.12191v3: results map

Line numbers refer to `main.tex` of the arXiv **v3** source of arXiv:2608.12191 as replaced on 2026-12-27/28, last replacement v3r5 (the "TeX source" download of v3; `main.tex` SHA-256 `ad511b62b562c3e3c7a4341d9312f3fff015d138153072fb994c818007dff80d`; earlier uploads of v3 have other line numbers or text). Generated from the `v3:` tags in the Lean docstrings by `scripts/check_v3_refs.py MAIN_TEX --map docs/V3-RESULTS-MAP.md`; do not edit by hand.

A label row gives the line of its `\label`; a row `l. N–M` is an unlabelled span of text containing the claim. "Beyond" lists Lean results with no printed counterpart in v3, with the passage they relate to. The Caveat column copies the `v3-note:` of a declaration: how its statement relates to the tagged claim (inputs taken as hypotheses, weaker forms, what is not modelled). Rows without a caveat formalize the tagged claim as stated, in the setting described by the module docstring (an abstract model, or cited classical inputs taken as hypotheses).

1581 tagged declarations, 422 paper references, 800 beyond-the-paper tags.

## 1 Introduction

### Formalization

| Reference | v3 line | Lean declaration(s) | Module | Caveat |
|---|---|---|---|---|
| l. 516–518 | 516–518 | `K3Atoms.ProdResonance.ProdPhaseData.resonance_single_wall`, `K3Atoms.ProdResonance.ProdPhaseData.resonance_single_wall_K0` | K3Atoms.ProdResonance | `resonance_single_wall`: Conditional on `GapHyp` for the factor gap (as `EntryTime.resonance_single_wall`) and on `ProdPhaseData` (eq:prodZ with lifted phases, continuous and normalised at `0⁺`); `γ₁ = γ₂ = g` is derived. Wall-time and region bookkeeping of parts (2)-(3) only.; `resonance_single_wall_K0`: Conditional on `K0Input` for the factor gap and on `ProdPhaseData`; `γ₁ = γ₂ = g` is derived. Wall-time and region bookkeeping of parts (2)-(3) only. |

## 3 Conventions and preliminaries

### 3.1 Hearts, stability conditions, and quasi-convergence

| Reference | v3 line | Lean declaration(s) | Module | Caveat |
|---|---|---|---|---|
| l. 1044–1046 | 1044–1046 | `K3Atoms.KrzSelection.SelectionData.Geometric` | K3Atoms.KrzSelection |  |
| l. 1048–1049 | 1048–1049 | `K3Atoms.ExtExceptional.Exceptional` | K3Atoms.ExtExceptional |  |
| l. 1048–1051 | 1048–1051 | `K3Atoms.ExtExceptional.ExtExc` | K3Atoms.ExtExceptional |  |
| l. 1055–1056 | 1055–1056 | `K3Atoms.ExtExceptional.Strong` | K3Atoms.ExtExceptional |  |
| l. 1055–1060 | 1055–1060 | `K3Atoms.ExtExceptional.extExceptional_shift_iff` | K3Atoms.ExtExceptional |  |
| l. 1064–1071 | 1064–1071 | `K3Atoms.QuasiConvergence.Profile.QuasiConvergent` | K3Atoms.QuasiConvergence |  |

### 3.2 Quantum central charge paths

| Reference | v3 line | Lean declaration(s) | Module | Caveat |
|---|---|---|---|---|
| l. 1116–1119 | 1116–1119 | `K3Atoms.LiftUniqueness.lift_unique`, `K3Atoms.LiftUniqueness.lift_unique_Ici` | K3Atoms.LiftUniqueness |  |

### 3.3 Glued chambers, sectoriality, binding objects

| Reference | v3 line | Lean declaration(s) | Module | Caveat |
|---|---|---|---|---|
| `def:sectorial` | 1184 | `K3Atoms.Sectoriality.Sectorial`, `K3Atoms.Sectoriality.SplitSectorial`, `K3Atoms.Sectoriality.sectorial_of_splitSectorial`, `K3Atoms.SectorialityLemma.HeartSplitSectorial` | K3Atoms.Sectoriality, K3Atoms.SectorialityLemma |  |
| l. 1194–1198 | 1194–1198 | `K3Atoms.Sectoriality.exists_shifts_semistable_sum_iff` | K3Atoms.Sectoriality | `exists_shifts_semistable_sum_iff`: Repackages the model axiom `semistable_sum` (a sum of semistables is semistable iff the phases agree). The Lean statement shifts the two summands separately (`E₁[j] ⊕ E₂[k]`); a common shift of `E₁ ⊕ E₂` would not suffice. |
| l. 1196–1198 | 1196–1198 | `K3Atoms.PhaseAlignment.aligned_iff_int` | K3Atoms.PhaseAlignment |  |
| l. 1199–1200 | 1199–1200 | `K3Atoms.Sectoriality.sectorial_of_splitSectorial` | K3Atoms.Sectoriality |  |
| l. 1199–1204 | 1199–1204 | `K3Atoms.Sectoriality.Model` | K3Atoms.Sectoriality |  |
| l. 1200–1204 | 1200–1204 | `K3Atoms.Sectoriality.OldSectorial`, `K3Atoms.Sectoriality.not_oldSectorial_of_aligned` | K3Atoms.Sectoriality |  |
| l. 1205–1211 | 1205–1211 | `K3Atoms.P1Classes.P1_lineBundle_single_factor_iff`, `K3Atoms.SectorialityLemma.Binding` | K3Atoms.P1Classes, K3Atoms.SectorialityLemma |  |

### 3.4 The Sectoriality Lemma

| Reference | v3 line | Lean declaration(s) | Module | Caveat |
|---|---|---|---|---|
| l. 1222–1227 | 1222–1227 | `K3Atoms.SectorialityLemma.SectData` | K3Atoms.SectorialityLemma |  |
| `lem:sectoriality` | 1229 | `K3Atoms.SectorialityLemma.window`, `K3Atoms.SectorialityLemma.Separated`, `K3Atoms.SectorialityLemma.SectData`, `K3Atoms.SectorialityLemma.separated_of_sup_lt_inf`, `K3Atoms.SectorialityLemma.semistable_mem_factor`, `K3Atoms.SectorialityLemma.stable_stableI`, `K3Atoms.SectorialityLemma.semistable_semistableI`, `K3Atoms.SectorialityLemma.heartSplitSectorial`, `K3Atoms.SectorialityLemma.no_binding`, `K3Atoms.SectorialityLemma.sectoriality_lemma` | K3Atoms.SectorialityLemma |  |
| `lem:orth` | 1288 | `K3Atoms.Gluing.GluedHeart`, `K3Atoms.Gluing.GluedHeart.OrthHyp`, `K3Atoms.Gluing.GluedHeart.orth_decomp`, `K3Atoms.Gluing.GluedHeart.stableA_iff_stableI`, `K3Atoms.Gluing.GluedHeart.dsum_inHeart`, `K3Atoms.Gluing.GluedHeart.orth_sectorial`, `K3Atoms.Gluing.GluedHeart.orth_stable_iff`, `K3Atoms.Gluing.EntryEnv.OrthHyp`, `K3Atoms.KrzSelection.sel_of_orth`, `K3Atoms.SectorialityLemma.orth_semistableA_iff_semistableI`, `K3Atoms.SectorialityLemma.orth_heartSplitSectorial`, `K3Atoms.SectorialityLemma.orth_semistable_iff` | K3Atoms.Gluing, K3Atoms.KrzSelection, K3Atoms.SectorialityLemma |  |
| l. 1308–1310 | 1308–1310 | `K3Atoms.Gluing.GluedHeart.InHeart` | K3Atoms.Gluing |  |
| l. 1311–1317 | 1311–1317 | `K3Atoms.Gluing.GluedHeart.orth_decomp` | K3Atoms.Gluing |  |
| l. 1317–1324 | 1317–1324 | `K3Atoms.Gluing.GluedHeart.sub_mem` | K3Atoms.Gluing |  |
| l. 1324–1326 | 1324–1326 | `K3Atoms.Gluing.GluedHeart.stableA_iff_stableI` | K3Atoms.Gluing |  |
| l. 1326–1327 | 1326–1327 | `K3Atoms.Gluing.GluedHeart.orth_sectorial` | K3Atoms.Gluing |  |
| `prop:entry-criterion` | 1343 | `K3Atoms.Gluing.EntryEnv`, `K3Atoms.Gluing.EntryEnv.Criterion`, `K3Atoms.Gluing.EntryEnv.entry_criterion`, `K3Atoms.Gluing.EntryGlue.orthHyp` | K3Atoms.Gluing |  |
| l. 1350–1352 | 1350–1352 | `K3Atoms.Gluing.EntryEnv.k` | K3Atoms.Gluing |  |
| l. 1370 | 1370 | `K3Atoms.Gluing.EntryEnv.k`, `K3Atoms.Gluing.EntryEnv.k_bounds` | K3Atoms.Gluing |  |
| l. 1370–1372 | 1370–1372 | `K3Atoms.Gluing.EntryEnv.InHeartT` | K3Atoms.Gluing |  |
| l. 1376–1391 | 1376–1391 | `K3Atoms.Gluing.EntryEnv.OrthHyp`, `K3Atoms.Gluing.EntryGlue` | K3Atoms.Gluing |  |

## 4 The projective line

| Reference | v3 line | Lean declaration(s) | Module | Caveat |
|---|---|---|---|---|
| l. 1408–1411 | 1408–1411 | `K3Atoms.MirrorModels.P1_critical`, `K3Atoms.MirrorModels.Wu`, `K3Atoms.MirrorModels.P1_crit_values`, `K3Atoms.MirrorModels.P1_deriv_x` | K3Atoms.MirrorModels | `P1_critical`: Algebra only (the expressions `1 − q/x²` and `x + q/x` are written out); the computed derivatives are `P1_deriv_x`, `P1_crit_values`, `deriv_deriv_Wu`. |
| `conv:P1` | 1427 | `K3Atoms.MirrorModels.P1_critical`, `K3Atoms.MirrorModels.P1_crit_values` | K3Atoms.MirrorModels | `P1_critical`: Algebra only (the expressions `1 − q/x²` and `x + q/x` are written out); the computed derivatives are `P1_deriv_x`, `P1_crit_values`, `deriv_deriv_Wu`. |
| `eq:sdef` | 1432 | `K3Atoms.MirrorModels.phase_slope_gap` | K3Atoms.MirrorModels |  |
| `eq:gap` | 1448 | `K3Atoms.GapMonotone.K0Input`, `K3Atoms.MirrorModels.phase_slope_gap`, `K3Atoms.ProdResonance.ProdPhaseData.gap` | K3Atoms.GapMonotone, K3Atoms.MirrorModels, K3Atoms.ProdResonance | `K0Input`: The fields are DLMF facts true of the principal-branch `K₀`, `I₀`. All are proved for `Complex.besselK₀`, `Complex.besselI 0`, `F := gapF`: all but `lift`, `g_cont`, `g_zero` in `K3Atoms.BesselK0Input` (`K0Input.ofBessel`), and the existence of a gap `g` with those three in `K3Atoms.BesselK0Gap` (`exists_gap_lift`, `K0Input.gap_monotone_besselK₀'`, which also gives the asymptote with the constant `1/2` and real-analyticity of `g`). |
| `lem:P1-extent` | 1481 | `K3Atoms.UniformSplitting.GapGtOne`, `K3Atoms.UniformSplitting.p1_gap`, `K3Atoms.UniformSplitting.SplitModel.uniform_splitting` | K3Atoms.UniformSplitting | `uniform_splitting`: The stable spectrum (the stable objects are the shifts of the `E_i`, the first sentence of the tagged statements) is the input field `spectrum`; proved here is the split-sectoriality clause, given the spectrum. |
| l. 1496–1504 | 1496–1504 | `K3Atoms.UniformSplitting.SplitModel.indecomposable_semistable`, `K3Atoms.UniformSplitting.SplitModel.no_new_stable` | K3Atoms.UniformSplitting | `indecomposable_semistable`: Given the input field `spectrum` (stables = shifts of the `E_i`); at an alignment the spectrum itself comes from Lemma `lem:orth`, not from this theorem.; `no_new_stable`: The pseudo-wall step only: the stable spectrum (field `spectrum`) and closedness of semistability (`hsemi`) are inputs. |
| l. 1500–1503 | 1500–1503 | `K3Atoms.UniformSplitting.homP1` | K3Atoms.UniformSplitting |  |
| l. 1505–1508 | 1505–1508 | `K3Atoms.UniformSplitting.ext1_zero_of_equal_phase`, `K3Atoms.UniformSplitting.SplitModel.eq_bigSum_of_filt`, `K3Atoms.UniformSplitting.SplitModel.eq_bigSum_jh` | K3Atoms.UniformSplitting |  |
| `lem:gap-monotone` | 1512 | `K3Atoms.BesselK0Estimates.norm_gapF_add_le`, `K3Atoms.BesselK0Estimates.abs_re_gapF_sub_le`, `K3Atoms.BesselK0Estimates.norm_gapF_le_log_sq`, `K3Atoms.BesselK0Estimates.abs_re_gapF_le_log_sq`, `K3Atoms.BesselK0Gap.analyticOnNhd_gap`, `K3Atoms.BesselK0Gap.abs_gap_sub_le_besselK₀`, `K3Atoms.BesselK0Gap.tendsto_gap_sub_besselK₀`, `K3Atoms.GapMonotone.K0Input.gap_monotone_besselK₀'`, `K3Atoms.GapMonotone.K0Input.gap_monotone_besselK₀`, `K3Atoms.EntryTime.GapHyp`, `K3Atoms.EntryTime.GapHyp.strictMonoOn`, `K3Atoms.EntryTime.GapHyp.exists_unique_crossing`, `K3Atoms.EntryTime.GapHyp.τ₀`, `K3Atoms.EntryTime.entry_time_t`, `K3Atoms.GapMonotone.BesselGapInput`, `K3Atoms.GapMonotone.BesselGapInput.reF_pos`, `K3Atoms.GapMonotone.gap_eq_of_reflect_upper`, `K3Atoms.GapMonotone.gap_eq_of_reflect`, `K3Atoms.GapMonotone.K0Input`, `K3Atoms.GapMonotone.K0Input.gap_monotone`, `K3Atoms.GapMonotone.K0Input.τ₀_reflect` | K3Atoms.BesselK0Estimates, K3Atoms.BesselK0Gap, K3Atoms.BesselK0Input, K3Atoms.EntryTime, K3Atoms.GapMonotone | `norm_gapF_le_log_sq`: v3 states `Re F(w) = O(1/log²\|w\|)` as `w → 0` in the closed upper half-plane; the bound holds for `\|F\|` and in a full punctured neighbourhood of `0`.; `abs_gap_sub_le_besselK₀`: The route avoids v3's sharper claims (`F = −(2i/π)w + O(1/\|w\|)` uniformly, `Re F = O(1/log²\|w\|)` at `0`, continuity in `ψ` up to `[0, π]`): Cauchy's theorem for `F ∘ exp` on an annular sector reduces the constant to the positive axis, where `arg S = arg ρ − π/2` exactly, `ρ = i e^{2w} S`, `S = Q(−w)/Q(w)`; only the first-order uniform asymptotics of `K₀` are used.; `gap_monotone_besselK₀'`: `K₀ := Complex.besselK₀`, `I₀ := Complex.besselI 0`; no hypotheses remain. The symmetry `τ₀(π − ψ) = τ₀(ψ)` is `K0Input.τ₀_reflect`; real-analyticity is `analyticOnNhd_gap`.; `gap_monotone_besselK₀`: `K₀ := Complex.besselK₀`, `I₀ := Complex.besselI 0`; the lift is a hypothesis here; its existence is `BesselK0Gap.exists_gap_lift`, and `K0Input.gap_monotone_besselK₀'` is the hypothesis-free form.; `gap_eq_of_reflect_upper`: Takes the reflection as a hypothesis; for the actual `F` it is derived (`K0Input.F_reflect`, `K0Input.τ₀_reflect`).; `gap_eq_of_reflect`: Takes the reflection as a hypothesis; for the actual `F` it is derived (`K0Input.F_reflect`, `K0Input.τ₀_reflect`).; `K0Input`: The fields are DLMF facts true of the principal-branch `K₀`, `I₀`. All are proved for `Complex.besselK₀`, `Complex.besselI 0`, `F := gapF`: all but `lift`, `g_cont`, `g_zero` in `K3Atoms.BesselK0Input` (`K0Input.ofBessel`), and the existence of a gap `g` with those three in `K3Atoms.BesselK0Gap` (`exists_gap_lift`, `K0Input.gap_monotone_besselK₀'`, which also gives the asymptote with the constant `1/2` and real-analyticity of `g`). |
| l. 1528–1534 | 1528–1534 | `K3Atoms.GapMonotone.K0Input.hasDerivAt` | K3Atoms.GapMonotone |  |
| l. 1535–1538 | 1535–1538 | `K3Atoms.GapMonotone.K0Input.differentiableOn_F` | K3Atoms.GapMonotone |  |
| l. 1538–1540 | 1538–1540 | `K3Atoms.GapMonotone.re_boundary`, `K3Atoms.GapMonotone.K0Input.boundary` | K3Atoms.GapMonotone |  |
| l. 1540–1545 | 1540–1545 | `K3Atoms.GapMonotone.K0Input.bounded_below` | K3Atoms.GapMonotone |  |
| l. 1541–1542 | 1541–1542 | `K3Atoms.BesselK0Estimates.norm_gapF_add_le` | K3Atoms.BesselK0Estimates |  |
| l. 1541–1543 | 1541–1543 | `K3Atoms.BesselK0Estimates.abs_re_gapF_sub_le` | K3Atoms.BesselK0Estimates |  |
| l. 1543–1546 | 1543–1546 | `K3Atoms.GapMonotone.BesselGapInput.exists_re_ne_zero` | K3Atoms.GapMonotone |  |
| l. 1543–1547 | 1543–1547 | `K3Atoms.GapMonotone.re_nonneg_upperHalfPlane`, `K3Atoms.GapMonotone.re_pos_upperHalfPlane` | K3Atoms.GapMonotone |  |
| l. 1543–1548 | 1543–1548 | `K3Atoms.GapMonotone.BesselGapInput.reF_pos` | K3Atoms.GapMonotone |  |
| l. 1549 | 1549 | `K3Atoms.BesselK0Gap.analyticOnNhd_gap`, `K3Atoms.GapMonotone.K0Input.gap_monotone_besselK₀'` | K3Atoms.BesselK0Gap | `gap_monotone_besselK₀'`: `K₀ := Complex.besselK₀`, `I₀ := Complex.besselI 0`; no hypotheses remain. The symmetry `τ₀(π − ψ) = τ₀(ψ)` is `K0Input.τ₀_reflect`; real-analyticity is `analyticOnNhd_gap`. |
| l. 1549–1550 | 1549–1550 | `K3Atoms.GapMonotone.K0Input.small` | K3Atoms.GapMonotone |  |
| l. 1550–1553 | 1550–1553 | `K3Atoms.GapMonotone.K0Input.large` | K3Atoms.GapMonotone |  |
| l. 1554–1555 | 1554–1555 | `K3Atoms.BesselK0Estimates.norm_gapF_add_le` | K3Atoms.BesselK0Estimates |  |
| l. 1556 | 1556 | `K3Atoms.BesselK0Estimates.norm_gapF_le_log_sq`, `K3Atoms.BesselK0Estimates.abs_re_gapF_le_log_sq` | K3Atoms.BesselK0Estimates | `norm_gapF_le_log_sq`: v3 states `Re F(w) = O(1/log²\|w\|)` as `w → 0` in the closed upper half-plane; the bound holds for `\|F\|` and in a full punctured neighbourhood of `0`. |
| l. 1586–1587 | 1586–1587 | `K3Atoms.GapMonotone.K0Input.large` | K3Atoms.GapMonotone |  |
| l. 1587–1589 | 1587–1589 | `K3Atoms.GapMonotone.re_reflect`, `K3Atoms.GapMonotone.gap_eq_of_reflect_upper`, `K3Atoms.GapMonotone.gap_eq_of_reflect`, `K3Atoms.GapMonotone.K0Input.K0_reflect`, `K3Atoms.GapMonotone.K0Input.F_reflect`, `K3Atoms.GapMonotone.K0Input.τ₀_reflect` | K3Atoms.GapMonotone | `gap_eq_of_reflect_upper`: Takes the reflection as a hypothesis; for the actual `F` it is derived (`K0Input.F_reflect`, `K0Input.τ₀_reflect`).; `gap_eq_of_reflect`: Takes the reflection as a hypothesis; for the actual `F` it is derived (`K0Input.F_reflect`, `K0Input.τ₀_reflect`). |
| `prop:P1-entry` | 1619 | `K3Atoms.EntryTime.entry_time_t`, `K3Atoms.GapMonotone.BesselGapInput.entry_time_t`, `K3Atoms.GapMonotone.K0Input.entry_time_t`, `K3Atoms.P1Classes.P1_lineBundle_binding_iff` | K3Atoms.EntryTime, K3Atoms.GapMonotone, K3Atoms.P1Classes |  |
| l. 1654–1659 | 1654–1659 | `K3Atoms.P1Classes.P1_lineBundle_class`, `K3Atoms.P1Classes.P1_skyscraper_class` | K3Atoms.P1Classes |  |
| l. 1654–1661 | 1654–1661 | `K3Atoms.P1Classes.chO`, `K3Atoms.P1Classes.P1_lineBundle_binding_iff`, `K3Atoms.P1Classes.P1_lineBundle_single_factor_iff` | K3Atoms.P1Classes |  |

## 5 The product at resonance

| Reference | v3 line | Lean declaration(s) | Module | Caveat |
|---|---|---|---|---|
| l. 1720–1723 | 1720–1723 | `K3Atoms.MirrorModels.P1xP1_critical`, `K3Atoms.MirrorModels.W2`, `K3Atoms.MirrorModels.P1xP1_crit`, `K3Atoms.MirrorModels.P1xP1_crit_data` | K3Atoms.MirrorModels | `P1xP1_critical`: Algebra only; the computed critical point, log-Hessian and determinant are `P1xP1_crit_data`. |

### 5.1 Homological bookkeeping

| Reference | v3 line | Lean declaration(s) | Module | Caveat |
|---|---|---|---|---|
| `lem:ext` | 1763 | `K3Atoms.ExtExceptional.homP1P1`, `K3Atoms.ExtExceptional.homP1P1_exceptional`, `K3Atoms.ExtExceptional.homP1P1_strong`, `K3Atoms.KunnethTables.rhom_collection`, `K3Atoms.KunnethTables.orthogonal_middle` | K3Atoms.ExtExceptional, K3Atoms.KunnethTables | `rhom_collection`: Strong exceptional only. Fullness (generation of `D^b(ℙ¹ × ℙ¹)`) is not formalised: Mathlib has no bounded derived category of coherent sheaves and no Beilinson resolution, and an abstract model with generation as a field would assume the claim. Its K-theoretic consequence (the four classes are a `ℤ`-basis of the Chern-character lattice) is `collection_K0_basis`. |
| l. 1788–1790 | 1788–1790 | `K3Atoms.KunnethTables.rhom_O_neg_one_left`, `K3Atoms.KunnethTables.rhom_O_neg_one_right`, `K3Atoms.KunnethTables.backward_has_neg_one` | K3Atoms.KunnethTables |  |

### 5.2 The path

| Reference | v3 line | Lean declaration(s) | Module | Caveat |
|---|---|---|---|---|
| `eq:prodZ` | 1811 | `K3Atoms.ProdResonance.ProdPhaseData` | K3Atoms.ProdResonance |  |
| l. 1819–1822 | 1819–1822 | `K3Atoms.ExtExceptional.prodPhases` | K3Atoms.ExtExceptional |  |
| `lem:prod-path` | 1824 | `K3Atoms.EntryTime.resonance_single_wall`, `K3Atoms.ExtExceptional.ProdCase`, `K3Atoms.ExtExceptional.prodGlued_iff`, `K3Atoms.GapMonotone.BesselGapInput.resonance_single_wall`, `K3Atoms.GapMonotone.K0Input.resonance_single_wall`, `K3Atoms.LiftUniqueness.lift_unique_Ioi`, `K3Atoms.ProdResonance.ProdPhaseData.resonance_single_wall`, `K3Atoms.ProdResonance.ProdPhaseData.resonance_single_wall_K0` | K3Atoms.EntryTime, K3Atoms.ExtExceptional, K3Atoms.GapMonotone, K3Atoms.LiftUniqueness, K3Atoms.ProdResonance | `resonance_single_wall`: Takes `γ₁ = γ₂ = g` as hypotheses; they are derived from eq:prodZ (with lifted phases normalised at `0⁺`) in `ProdResonance.ProdPhaseData.γ_eq_gap`, and the derived form is `ProdResonance.ProdPhaseData.resonance_single_wall`. Only the wall-time and selection-region bookkeeping of parts (2)-(3) is formalised; part (1) and the degenerate heart at `t₀` are not.; `resonance_single_wall`: Takes `γ₁ = γ₂ = g` as hypotheses; they are derived from eq:prodZ (with lifted phases normalised at `0⁺`) in `ProdResonance.ProdPhaseData.γ_eq_gap`, and the derived form is `ProdResonance.ProdPhaseData.resonance_single_wall`. Only the wall-time and selection-region bookkeeping of parts (2)-(3) is formalised; part (1) and the degenerate heart at `t₀` are not.; `resonance_single_wall`: Takes `γ₁ = γ₂ = g` as hypotheses; they are derived from eq:prodZ (with lifted phases normalised at `0⁺`) in `ProdResonance.ProdPhaseData.γ_eq_gap`, and the derived form is `ProdResonance.ProdPhaseData.resonance_single_wall`. Only the wall-time and selection-region bookkeeping of parts (2)-(3) is formalised; part (1) and the degenerate heart at `t₀` are not.; `resonance_single_wall`: Conditional on `GapHyp` for the factor gap (as `EntryTime.resonance_single_wall`) and on `ProdPhaseData` (eq:prodZ with lifted phases, continuous and normalised at `0⁺`); `γ₁ = γ₂ = g` is derived. Wall-time and region bookkeeping of parts (2)-(3) only.; `resonance_single_wall_K0`: Conditional on `K0Input` for the factor gap and on `ProdPhaseData`; `γ₁ = γ₂ = g` is derived. Wall-time and region bookkeeping of parts (2)-(3) only. |
| l. 1836–1843 | 1836–1843 | `K3Atoms.ExtExceptional.ProdCase` | K3Atoms.ExtExceptional |  |
| l. 1842–1843 | 1842–1843 | `K3Atoms.ExtExceptional.prodGlued_diag_iff` | K3Atoms.ExtExceptional |  |
| l. 1876–1880 | 1876–1880 | `K3Atoms.ExtExceptional.GluedFromShifts` | K3Atoms.ExtExceptional |  |
| l. 1907–1909 | 1907–1909 | `K3Atoms.LiftUniqueness.lift_unique_Ioi` | K3Atoms.LiftUniqueness |  |

### 5.3 Exact consequences of the swap symmetry

| Reference | v3 line | Lean declaration(s) | Module | Caveat |
|---|---|---|---|---|
| `lem:swap` | 1917 | `K3Atoms.LiftUniqueness.lift_symm`, `K3Atoms.MirrorModels.P1xP1_swap`, `K3Atoms.P1Classes.P1xP1_delta_class`, `K3Atoms.ProdResonance.ProdPhaseData.phase_locked` | K3Atoms.LiftUniqueness, K3Atoms.MirrorModels, K3Atoms.P1Classes, K3Atoms.ProdResonance | `lift_symm`: Proves `τ σ_t = σ_t`; the step from it to the equal phases `φ_t(O(0,1)) = φ_t(O(1,0))` of `lem:swap`(2) is not modelled (the equal phases themselves are derived from eq:prodZ, by another route, in `ProdResonance.ProdPhaseData.phase_locked`).; `P1xP1_swap`: Only the clause "`τ` preserves `W`" of `lem:swap`; eq:locking is `ProdResonance.ProdPhaseData.locking` (from eq:prodZ); `Z_t(δ) ≡ 0` on `K₀` is not formalised.; `phase_locked`: Equal lifted phases, from eq:locking, continuity and the normalisation at `0⁺`; the stability of the two objects (Lemma `lem:prod-path`(5)) is not modelled. |
| `eq:locking` | 1923 | `K3Atoms.ProdResonance.ProdPhaseData.locking` | K3Atoms.ProdResonance |  |
| l. 1947–1952 | 1947–1952 | `K3Atoms.LiftUniqueness.lift_symm`, `K3Atoms.ProdResonance.ProdPhaseData.phase_locked` | K3Atoms.LiftUniqueness, K3Atoms.ProdResonance | `lift_symm`: Proves `τ σ_t = σ_t`; the step from it to the equal phases `φ_t(O(0,1)) = φ_t(O(1,0))` of `lem:swap`(2) is not modelled (the equal phases themselves are derived from eq:prodZ, by another route, in `ProdResonance.ProdPhaseData.phase_locked`).; `phase_locked`: Equal lifted phases, from eq:locking, continuity and the normalisation at `0⁺`; the stability of the two objects (Lemma `lem:prod-path`(5)) is not modelled. |

### 5.4 Asymptotics and chamber entry

| Reference | v3 line | Lean declaration(s) | Module | Caveat |
|---|---|---|---|---|
| l. 1992–1997 | 1992–1997 | `K3Atoms.ProdResonance.ProdPhaseData`, `K3Atoms.ProdResonance.ProdPhaseData.γ₁_eq`, `K3Atoms.ProdResonance.ProdPhaseData.γ₂_eq`, `K3Atoms.ProdResonance.ProdPhaseData.γ_eq_gap` | K3Atoms.ProdResonance |  |
| `lem:prod-extent` | 2002 | `K3Atoms.UniformSplitting.GapGtOne`, `K3Atoms.UniformSplitting.prod_gap`, `K3Atoms.UniformSplitting.SplitModel.uniform_splitting` | K3Atoms.UniformSplitting | `uniform_splitting`: The stable spectrum (the stable objects are the shifts of the `E_i`, the first sentence of the tagged statements) is the input field `spectrum`; proved here is the split-sectoriality clause, given the spectrum. |
| l. 2033–2037 | 2033–2037 | `K3Atoms.UniformSplitting.SplitModel.no_new_stable` | K3Atoms.UniformSplitting | `no_new_stable`: The pseudo-wall step only: the stable spectrum (field `spectrum`) and closedness of semistability (`hsemi`) are inputs. |
| l. 2037 | 2037 | `K3Atoms.UniformSplitting.SplitModel.indecomposable_semistable` | K3Atoms.UniformSplitting | `indecomposable_semistable`: Given the input field `spectrum` (stables = shifts of the `E_i`); at an alignment the spectrum itself comes from Lemma `lem:orth`, not from this theorem. |
| l. 2038–2044 | 2038–2044 | `K3Atoms.UniformSplitting.prod_ext1_zero` | K3Atoms.UniformSplitting |  |
| l. 2041–2044 | 2041–2044 | `K3Atoms.UniformSplitting.ext1_zero_of_equal_phase`, `K3Atoms.UniformSplitting.ext1_zero_of_equal_phase_symm` | K3Atoms.UniformSplitting |  |
| `prop:prod-entry` | 2047 | `K3Atoms.EntryTime.resonance_single_wall`, `K3Atoms.GapMonotone.BesselGapInput.resonance_single_wall`, `K3Atoms.GapMonotone.K0Input.resonance_single_wall`, `K3Atoms.ProdResonance.ProdPhaseData.γ_eq_gap`, `K3Atoms.ProdResonance.ProdPhaseData.resonance_single_wall`, `K3Atoms.ProdResonance.ProdPhaseData.resonance_single_wall_K0` | K3Atoms.EntryTime, K3Atoms.GapMonotone, K3Atoms.ProdResonance | `resonance_single_wall`: Takes `γ₁ = γ₂ = g` as hypotheses; they are derived from eq:prodZ (with lifted phases normalised at `0⁺`) in `ProdResonance.ProdPhaseData.γ_eq_gap`, and the derived form is `ProdResonance.ProdPhaseData.resonance_single_wall`. Only the wall-time and selection-region bookkeeping of parts (2)-(3) is formalised; part (1) and the degenerate heart at `t₀` are not.; `resonance_single_wall`: Takes `γ₁ = γ₂ = g` as hypotheses; they are derived from eq:prodZ (with lifted phases normalised at `0⁺`) in `ProdResonance.ProdPhaseData.γ_eq_gap`, and the derived form is `ProdResonance.ProdPhaseData.resonance_single_wall`. Only the wall-time and selection-region bookkeeping of parts (2)-(3) is formalised; part (1) and the degenerate heart at `t₀` are not.; `resonance_single_wall`: Takes `γ₁ = γ₂ = g` as hypotheses; they are derived from eq:prodZ (with lifted phases normalised at `0⁺`) in `ProdResonance.ProdPhaseData.γ_eq_gap`, and the derived form is `ProdResonance.ProdPhaseData.resonance_single_wall`. Only the wall-time and selection-region bookkeeping of parts (2)-(3) is formalised; part (1) and the degenerate heart at `t₀` are not.; `resonance_single_wall`: Conditional on `GapHyp` for the factor gap (as `EntryTime.resonance_single_wall`) and on `ProdPhaseData` (eq:prodZ with lifted phases, continuous and normalised at `0⁺`); `γ₁ = γ₂ = g` is derived. Wall-time and region bookkeeping of parts (2)-(3) only.; `resonance_single_wall_K0`: Conditional on `K0Input` for the factor gap and on `ProdPhaseData`; `γ₁ = γ₂ = g` is derived. Wall-time and region bookkeeping of parts (2)-(3) only. |
| l. 2078–2080 | 2078–2080 | `K3Atoms.EntryTime.resonance_single_wall` | K3Atoms.EntryTime | `resonance_single_wall`: Takes `γ₁ = γ₂ = g` as hypotheses; they are derived from eq:prodZ (with lifted phases normalised at `0⁺`) in `ProdResonance.ProdPhaseData.γ_eq_gap`, and the derived form is `ProdResonance.ProdPhaseData.resonance_single_wall`. Only the wall-time and selection-region bookkeeping of parts (2)-(3) is formalised; part (1) and the degenerate heart at `t₀` are not. |
| `rem:koszul` | 2133 | `K3Atoms.P1Classes.P1xP1_point_class` | K3Atoms.P1Classes |  |

## 6 The perturbed resonance

| Reference | v3 line | Lean declaration(s) | Module | Caveat |
|---|---|---|---|---|
| `eq:splitting` | 2172 | `K3Atoms.SplittingTaylor.splitting`, `K3Atoms.SplittingTaylor.splitting_isBigO` | K3Atoms.SplittingTaylor | `splitting`: The definition; its derivation from `u = 2m(s₁e^{iε/2} + s₂)` with the matching of `O(0,1)`, `O(1,0)` is not checked (only the Taylor part is). |

### 6.2 Wall splitting

| Reference | v3 line | Lean declaration(s) | Module | Caveat |
|---|---|---|---|---|
| l. 2227–2236 | 2227–2236 | `K3Atoms.EntryTime.detuned_two_walls` | K3Atoms.EntryTime |  |
| l. 2236–2237 | 2236–2237 | `K3Atoms.WallSplitting.separation_isBigO` | K3Atoms.WallSplitting |  |
| l. 2239–2240 | 2239–2240 | `K3Atoms.WallSplitting.deriv_zero_of_symm`, `K3Atoms.WallSplitting.separation_isBigO_sq` | K3Atoms.WallSplitting | `deriv_zero_of_symm`: `τ₀(π − ψ) = τ₀(ψ)` is assumed for all real `ψ` (harmless: a symmetric extension exists and the conclusion is local at `π/2`); smoothness of `τ₀` is an input, as in the paper.; `separation_isBigO_sq`: `τ₀(π − ψ) = τ₀(ψ)` is assumed for all real `ψ` (harmless: a symmetric extension exists and the conclusion is local at `π/2`); smoothness of `τ₀` is an input, as in the paper. |

### 6.3 The crossover is not a wall

| Reference | v3 line | Lean declaration(s) | Module | Caveat |
|---|---|---|---|---|
| `prop:not-a-wall` | 2249 | `K3Atoms.UniformSplitting.prod_gap`, `K3Atoms.UniformSplitting.SplitModel.uniform_splitting` | K3Atoms.UniformSplitting | `uniform_splitting`: The stable spectrum (the stable objects are the shifts of the `E_i`, the first sentence of the tagged statements) is the input field `spectrum`; proved here is the split-sectoriality clause, given the spectrum. |
| l. 2273–2277 | 2273–2277 | `K3Atoms.PhaseAlignment.flicker_times`, `K3Atoms.PhaseAlignment.flicker_spacing`, `K3Atoms.PhaseAlignment.flicker_spacing_tendsto` | K3Atoms.PhaseAlignment | `flicker_times`: Exactly affine gap; a gap of bounded rate is `flicker_spacing`, the asymptotic spacing for `g′ → s` is `flicker_spacing_tendsto`.; `flicker_spacing`: `g` is an abstract differentiable gap; the bounds on `g′` are hypotheses.; `flicker_spacing_tendsto`: `g` is an abstract differentiable gap and the rate `g′ → s` is the hypothesis (the paper's "when `g_B` grows at the rate `s_f`"); that the paper's `g_B` has this rate is not formalised. |
| l. 2286–2288 | 2286–2288 | `K3Atoms.MirrorModels.clock_ratio` | K3Atoms.MirrorModels | `clock_ratio`: Leading order in `ε` (`ε > 0`); the `O(ε²)` term is not handled. |

## 7 The cubic fourfold: terminality, entry and protection

| Reference | v3 line | Lean declaration(s) | Module | Caveat |
|---|---|---|---|---|
| `eq:kuzSOD` | 2335 | `K3Atoms.KrzSelection.SelectionData.Kuz`, `K3Atoms.KrzSelection.SelectionData.KuzGluing` | K3Atoms.KrzSelection |  |
| l. 2345–2346 | 2345–2346 | `K3Atoms.Centroid.u`, `K3Atoms.Centroid.cube_eq_729_iff` | K3Atoms.Centroid |  |
| l. 2345–2352 | 2345–2352 | `K3Atoms.Centroid.charpoly_fourfold`, `K3Atoms.Centroid.hasEigenvalue_fourfold_iff` | K3Atoms.Centroid | `charpoly_fourfold`: Given the quantum-ring presentation quoted from [SS] (a definition here).; `hasEigenvalue_fourfold_iff`: Given the quantum-ring presentation quoted from [SS] (a definition here). |
| l. 2348–2354 | 2348–2354 | `K3Atoms.NaturalSOD.betti_sum` | K3Atoms.NaturalSOD |  |
| l. 2349–2354 | 2349–2354 | `K3Atoms.NaturalSOD.FourfoldData.finrank_ker_Lamb`, `K3Atoms.NaturalSOD.FourfoldData.ker_L_eq` | K3Atoms.NaturalSOD |  |
| l. 2350–2352 | 2350–2352 | `K3Atoms.Centroid.f4` | K3Atoms.Centroid |  |
| l. 2351–2354 | 2351–2354 | `K3Atoms.Centroid.fourfold_jordan_zero` | K3Atoms.Centroid |  |

### 7.1 Terminality of the coarse regions

| Reference | v3 line | Lean declaration(s) | Module | Caveat |
|---|---|---|---|---|
| `lem:CY-indec` | 2379 | `K3Atoms.CYIndec.SerreCat`, `K3Atoms.CYIndec.cy_indec` | K3Atoms.CYIndec |  |
| l. 2388–2389 | 2388–2389 | `K3Atoms.CYIndec.SOD` | K3Atoms.CYIndec |  |
| l. 2390–2396 | 2390–2396 | `K3Atoms.CYIndec.SOD.orthogonal` | K3Atoms.CYIndec |  |
| l. 2396–2400 | 2396–2400 | `K3Atoms.CYIndec.HH0Data` | K3Atoms.CYIndec |  |
| l. 2399–2400 | 2399–2400 | `K3Atoms.CYIndec.subsingleton_of_ringEquiv` | K3Atoms.CYIndec |  |

### 7.2 Entry and protection along glued quantum paths

| Reference | v3 line | Lean declaration(s) | Module | Caveat |
|---|---|---|---|---|
| `eq:degenerate` | 2478 | `K3Atoms.Centroid.degenerate_iff` | K3Atoms.Centroid |  |
| `eq:krz-path` | 2487 | `K3Atoms.MirrorModels.heartShift` | K3Atoms.MirrorModels |  |
| l. 2495–2498 | 2495–2498 | `K3Atoms.MirrorModels.heartShift`, `K3Atoms.MirrorModels.heartShift_spec`, `K3Atoms.MirrorModels.heartShift_unique` | K3Atoms.MirrorModels |  |
| l. 2499–2504 | 2499–2504 | `K3Atoms.RotationSymmetry.GradedData.Z` | K3Atoms.RotationSymmetry |  |
| l. 2502–2504 | 2502–2504 | `K3Atoms.RotationSymmetry.GradedData.Phi` | K3Atoms.RotationSymmetry |  |
| l. 2507 | 2507 | `K3Atoms.NaturalSOD.slope` | K3Atoms.NaturalSOD |  |
| `lem:z3-symmetry` | 2533 | `K3Atoms.RotationSymmetry.GradedData`, `K3Atoms.RotationSymmetry.GradedData.Phi_rotate`, `K3Atoms.RotationSymmetry.GradedData.Phi_rotate_apply`, `K3Atoms.RotationSymmetry.GradedData.Z_rotate`, `K3Atoms.RotationSymmetry.GradedData.Z_rotate_twist`, `K3Atoms.RotationSymmetry.GradedData.Z_eq_zero_of_perp` | K3Atoms.RotationSymmetry | `Phi_rotate_apply`: The grading of the small quantum product at `τ = 0` enters as the selection rule `T_sel` of `GradedData` (a hypothesis); `S(z)` is the formal `tsum`, convergence is not used.; `Z_rotate`: The grading of the small quantum product at `τ = 0` enters as the selection rule `T_sel` of `GradedData` (a hypothesis); `S(z)` is the formal `tsum`, convergence is not used.; `Z_eq_zero_of_perp`: `hdeg` and `hh` (`H^•_amb(Y)^⊥ = H^n_prim(Y)`, killed by `h ∪`, for a smooth cubic) and `hJ` (`J(−z) = S(z)^* 1`, and `J = I ∈ H^•_amb(Y)` by Givental's mirror theorem since `r ≥ 2`) are hypotheses; the reduction `z^{−μ} z^ρ α = α` and the vanishing are proved. |
| l. 2535–2536 | 2535–2536 | `K3Atoms.RotationSymmetry.GradedData.rot` | K3Atoms.RotationSymmetry |  |
| l. 2536–2537 | 2536–2537 | `K3Atoms.RotationSymmetry.GradedData.iota`, `K3Atoms.RotationSymmetry.GradedData.iotaInv` | K3Atoms.RotationSymmetry |  |
| l. 2537–2541 | 2537–2541 | `K3Atoms.RotationSymmetry.GradedData.Phi_rotate_apply` | K3Atoms.RotationSymmetry | `Phi_rotate_apply`: The grading of the small quantum product at `τ = 0` enters as the selection rule `T_sel` of `GradedData` (a hypothesis); `S(z)` is the formal `tsum`, convergence is not used. |
| l. 2540 | 2540 | `K3Atoms.RotationSymmetry.GradedData.zetaHalfN` | K3Atoms.RotationSymmetry |  |
| l. 2540–2541 | 2540–2541 | `K3Atoms.RotationSymmetry.GradedData.Phi_rotate` | K3Atoms.RotationSymmetry |  |
| l. 2543 | 2543 | `K3Atoms.RotationSymmetry.GradedData.Z_rotate` | K3Atoms.RotationSymmetry | `Z_rotate`: The grading of the small quantum product at `τ = 0` enters as the selection rule `T_sel` of `GradedData` (a hypothesis); `S(z)` is the formal `tsum`, convergence is not used. |
| l. 2545 | 2545 | `K3Atoms.RotationSymmetry.GradedData.Z_rotate_twist` | K3Atoms.RotationSymmetry |  |
| l. 2546 | 2546 | `K3Atoms.RotationSymmetry.GradedData.Z_eq_zero_of_perp` | K3Atoms.RotationSymmetry | `Z_eq_zero_of_perp`: `hdeg` and `hh` (`H^•_amb(Y)^⊥ = H^n_prim(Y)`, killed by `h ∪`, for a smooth cubic) and `hJ` (`J(−z) = S(z)^* 1`, and `J = I ∈ H^•_amb(Y)` by Givental's mirror theorem since `r ≥ 2`) are hypotheses; the reduction `z^{−μ} z^ρ α = α` and the vanishing are proved. |
| l. 2550 | 2550 | `K3Atoms.RotationSymmetry.GradedData.Phi` | K3Atoms.RotationSymmetry |  |
| l. 2550–2551 | 2550–2551 | `K3Atoms.RotationSymmetry.GradedData.S` | K3Atoms.RotationSymmetry |  |
| l. 2550–2552 | 2550–2552 | `K3Atoms.RotationSymmetry.GradedData.zmu`, `K3Atoms.RotationSymmetry.GradedData.zrho` | K3Atoms.RotationSymmetry |  |
| l. 2550–2555 | 2550–2555 | `K3Atoms.RotationSymmetry.GradedData` | K3Atoms.RotationSymmetry |  |
| l. 2553–2555 | 2553–2555 | `K3Atoms.RotationSymmetry.GradedData.S_rotate` | K3Atoms.RotationSymmetry |  |
| l. 2555–2558 | 2555–2558 | `K3Atoms.RotationSymmetry.GradedData.Phi_rotate` | K3Atoms.RotationSymmetry |  |
| l. 2556 | 2556 | `K3Atoms.RotationSymmetry.GradedData.zmu_rotate` | K3Atoms.RotationSymmetry |  |
| l. 2557 | 2557 | `K3Atoms.RotationSymmetry.GradedData.zrho_rotate` | K3Atoms.RotationSymmetry |  |
| l. 2558–2560 | 2558–2560 | `K3Atoms.RotationSymmetry.GradedData.Z_rotate` | K3Atoms.RotationSymmetry | `Z_rotate`: The grading of the small quantum product at `τ = 0` enters as the selection rule `T_sel` of `GradedData` (a hypothesis); `S(z)` is the formal `tsum`, convergence is not used. |
| l. 2559–2560 | 2559–2560 | `K3Atoms.RotationSymmetry.GradedData.integ_iotaInv` | K3Atoms.RotationSymmetry |  |
| l. 2560–2561 | 2560–2561 | `K3Atoms.RotationSymmetry.GradedData.Z_rotate_twist` | K3Atoms.RotationSymmetry |  |
| l. 2561–2567 | 2561–2567 | `K3Atoms.RotationSymmetry.GradedData.Z_eq_zero_of_perp` | K3Atoms.RotationSymmetry | `Z_eq_zero_of_perp`: `hdeg` and `hh` (`H^•_amb(Y)^⊥ = H^n_prim(Y)`, killed by `h ∪`, for a smooth cubic) and `hJ` (`J(−z) = S(z)^* 1`, and `J = I ∈ H^•_amb(Y)` by Givental's mirror theorem since `r ≥ 2`) are hypotheses; the reduction `z^{−μ} z^ρ α = α` and the vanishing are proved. |
| l. 2570–2577 | 2570–2577 | `K3Atoms.NaturalSOD.SectorData` | K3Atoms.NaturalSOD | `SectorData`: part (1) and the orthogonality `[α,β) = 0` for `c_u > c_{u'}` (asymptotic analysis) are hypotheses, not proved. |
| `prop:natural-sod` | 2624 | `K3Atoms.NaturalSOD.FourfoldData`, `K3Atoms.NaturalSOD.slopes`, `K3Atoms.NaturalSOD.SectorData`, `K3Atoms.NaturalSOD.natural_sod_two` | K3Atoms.NaturalSOD | `FourfoldData`: HRR `[Γ̂Ch E, Γ̂Ch F) = χ(E,F)`, Serre duality, `Ku(X) ⊂ ⟨O,O(1),O(2)⟩^⊥` and the ambient/primitive orthogonality are hypotheses (cited), not proved.; `SectorData`: part (1) and the orthogonality `[α,β) = 0` for `c_u > c_{u'}` (asymptotic analysis) are hypotheses, not proved.; `natural_sod_two`: from the hypotheses of `FourfoldData` (HRR, Serre duality) and `SectorData` (part (1), `dim 𝒜₀ = 24`, asymptotic orthogonality); the slope inequalities are proved (`slopes`). |
| l. 2631–2634 | 2631–2634 | `K3Atoms.NaturalSOD.natural_sod_two` | K3Atoms.NaturalSOD | `natural_sod_two`: from the hypotheses of `FourfoldData` (HRR, Serre duality) and `SectorData` (part (1), `dim 𝒜₀ = 24`, asymptotic orthogonality); the slope inequalities are proved (`slopes`). |
| l. 2638 | 2638 | `K3Atoms.NaturalSOD.slopes` | K3Atoms.NaturalSOD |  |
| l. 2638–2647 | 2638–2647 | `K3Atoms.NaturalSOD.FourfoldData.order_semiorth` | K3Atoms.NaturalSOD |  |
| l. 2702–2710 | 2702–2710 | `K3Atoms.NaturalSOD.SectorData`, `K3Atoms.NaturalSOD.natural_sod_two` | K3Atoms.NaturalSOD | `SectorData`: part (1) and the orthogonality `[α,β) = 0` for `c_u > c_{u'}` (asymptotic analysis) are hypotheses, not proved.; `natural_sod_two`: from the hypotheses of `FourfoldData` (HRR, Serre duality) and `SectorData` (part (1), `dim 𝒜₀ = 24`, asymptotic orthogonality); the slope inequalities are proved (`slopes`). |
| l. 2710–2722 | 2710–2722 | `K3Atoms.NaturalSOD.natural_sod_two` | K3Atoms.NaturalSOD | `natural_sod_two`: from the hypotheses of `FourfoldData` (HRR, Serre duality) and `SectorData` (part (1), `dim 𝒜₀ = 24`, asymptotic orthogonality); the slope inequalities are proved (`slopes`). |
| l. 2714–2718 | 2714–2718 | `K3Atoms.CubicKTheory.triangular`, `K3Atoms.NaturalSOD.FourfoldData.L_values`, `K3Atoms.NaturalSOD.FourfoldData.L_surjective` | K3Atoms.CubicKTheory, K3Atoms.NaturalSOD |  |
| l. 2717–2718 | 2717–2718 | `K3Atoms.CubicKTheory.chi4_O_table` | K3Atoms.CubicKTheory |  |
| l. 2718–2719 | 2718–2719 | `K3Atoms.NaturalSOD.FourfoldData.finrank_ker_L` | K3Atoms.NaturalSOD |  |
| l. 2719–2721 | 2719–2721 | `K3Atoms.NaturalSOD.FourfoldData.ku_mem_ker` | K3Atoms.NaturalSOD |  |
| l. 2720–2721 | 2720–2721 | `K3Atoms.CubicKTheory.serre4`, `K3Atoms.NaturalSOD.FourfoldData.serre_O_neg_one` | K3Atoms.CubicKTheory, K3Atoms.NaturalSOD |  |
| l. 2724 | 2724 | `K3Atoms.NaturalSOD.slope_9z` | K3Atoms.NaturalSOD |  |
| l. 2724–2726 | 2724–2726 | `K3Atoms.NaturalSOD.slopes` | K3Atoms.NaturalSOD |  |
| l. 2725 | 2725 | `K3Atoms.NaturalSOD.slope_9` | K3Atoms.NaturalSOD |  |
| l. 2725–2726 | 2725–2726 | `K3Atoms.NaturalSOD.slope_9z2`, `K3Atoms.NaturalSOD.slope_9_lt_9z2_iff` | K3Atoms.NaturalSOD |  |
| l. 2727–2728 | 2727–2728 | `K3Atoms.NaturalSOD.FourfoldData.serre_O_two` | K3Atoms.NaturalSOD |  |
| `lem:zero-sector` | 2765 | `K3Atoms.CubicKTheory.xi1`, `K3Atoms.CubicKTheory.xi2`, `K3Atoms.CubicKTheory.xi_mem`, `K3Atoms.CubicKTheory.xi_span`, `K3Atoms.KuzA2Lattice.comp_Psi_eq_smul_iff` | K3Atoms.CubicKTheory, K3Atoms.KuzA2Lattice |  |
| l. 2792–2795 | 2792–2795 | `K3Atoms.CubicKTheory.xi1`, `K3Atoms.CubicKTheory.xi2`, `K3Atoms.CubicKTheory.xi_mem`, `K3Atoms.CubicKTheory.xi_span` | K3Atoms.CubicKTheory |  |
| l. 2875–2877 | 2875–2877 | `K3Atoms.CubicKTheory.chi_A2`, `K3Atoms.KuzA2Lattice.chi`, `K3Atoms.KuzA2Lattice.chi4_emb` | K3Atoms.CubicKTheory, K3Atoms.KuzA2Lattice |  |
| l. 2877–2878 | 2877–2878 | `K3Atoms.CubicKTheory.gram_xi`, `K3Atoms.CubicKTheory.gram_xi_det` | K3Atoms.CubicKTheory |  |
| l. 2881–2882 | 2881–2882 | `K3Atoms.CubicKTheory.Psi4`, `K3Atoms.CubicKTheory.Psi3`, `K3Atoms.KuzA2Lattice.Psi4_emb` | K3Atoms.CubicKTheory, K3Atoms.KuzA2Lattice |  |
| l. 2891–2894 | 2891–2894 | `K3Atoms.KuzA2Lattice.comp_Psi_eq_smul_iff` | K3Atoms.KuzA2Lattice |  |
| l. 2892–2893 | 2892–2893 | `K3Atoms.CubicKTheory.Psi4_lam1`, `K3Atoms.CubicKTheory.Psi4_lam2`, `K3Atoms.KuzA2Lattice.Psi`, `K3Atoms.KuzA2Lattice.Psi4_emb` | K3Atoms.CubicKTheory, K3Atoms.KuzA2Lattice |  |
| l. 2892–2894 | 2892–2894 | `K3Atoms.CubicKTheory.Psi3_xi1`, `K3Atoms.CubicKTheory.Psi3_xi2` | K3Atoms.CubicKTheory |  |
| l. 2898–2899 | 2898–2899 | `K3Atoms.KuzA2Lattice.im_conj_mul_zeta3`, `K3Atoms.KuzA2Lattice.orient_of_zeta3` | K3Atoms.KuzA2Lattice |  |
| l. 2898–2904 | 2898–2904 | `K3Atoms.CubicKTheory.orient_A2` | K3Atoms.CubicKTheory |  |
| l. 2902–2903 | 2902–2903 | `K3Atoms.CubicKTheory.charge_PL` | K3Atoms.CubicKTheory |  |
| l. 2904–2906 | 2904–2906 | `K3Atoms.G3Inequalities.orient_xi` | K3Atoms.G3Inequalities |  |
| l. 2905–2906 | 2905–2906 | `K3Atoms.G3Inequalities.ZFP` | K3Atoms.G3Inequalities |  |
| `prop:twisted-path` | 2927 | `K3Atoms.ExtExceptional.twisted_extExceptional` | K3Atoms.ExtExceptional |  |
| `eq:nu-phases` | 2970 | `K3Atoms.ExtExceptional.twisted_shifts` | K3Atoms.ExtExceptional |  |
| l. 3049–3050 | 3049–3050 | `K3Atoms.ExtExceptional.twisted_rho_exists` | K3Atoms.ExtExceptional |  |
| l. 3068–3074 | 3068–3074 | `K3Atoms.ExtExceptional.twisted_shifts`, `K3Atoms.ExtExceptional.twisted_shifts_of_deriv` | K3Atoms.ExtExceptional |  |
| l. 3074–3075 | 3074–3075 | `K3Atoms.ExtExceptional.homO3` | K3Atoms.ExtExceptional |  |
| l. 3074–3077 | 3074–3077 | `K3Atoms.ExtExceptional.twisted_extExceptional` | K3Atoms.ExtExceptional |  |
| l. 3087–3090 | 3087–3090 | `K3Atoms.ExtExceptional.homLeZero_shift` | K3Atoms.ExtExceptional |  |
| l. 3141–3142 | 3141–3142 | `K3Atoms.QcPerturb.Gluing` | K3Atoms.QcPerturb |  |
| `lem:qc-perturb` | 3144 | `K3Atoms.QcPerturb.edist_slicing_vadd`, `K3Atoms.QcPerturb.Gluing`, `K3Atoms.QcPerturb.Gluing.path`, `K3Atoms.QcPerturb.Gluing.HLJRPath`, `K3Atoms.QcPerturb.Gluing.QcPerturbData`, `K3Atoms.QcPerturb.Gluing.QcPerturbData.eventually_edist_eq`, `K3Atoms.QcPerturb.Gluing.QcPerturbData.tendsto_edist`, `K3Atoms.QcPerturb.Gluing.QcPerturbData.tendsto_logMass_sub`, `K3Atoms.QcPerturb.Gluing.QcPerturbData.close`, `K3Atoms.QcPerturb.Gluing.QcPerturbData.qc_perturb`, `K3Atoms.QuasiConvergence.Profile.LimitSemistable`, `K3Atoms.QuasiConvergence.Profile.IsLimitHN`, `K3Atoms.QuasiConvergence.Profile.MassCondition`, `K3Atoms.QuasiConvergence.Profile.QuasiConvergent`, `K3Atoms.QuasiConvergence.Profile.PrecI`, `K3Atoms.QuasiConvergence.Profile.Prec`, `K3Atoms.QuasiConvergence.Profile.component`, `K3Atoms.QuasiConvergence.Profile.InducesSOD`, `K3Atoms.QuasiConvergence.Profile.Close`, `K3Atoms.QuasiConvergence.limitSemistable_iff_of_phi`, `K3Atoms.QuasiConvergence.Profile.Close.limitSemistable_iff`, `K3Atoms.QuasiConvergence.Profile.Close.isLimitHN_iff`, `K3Atoms.QuasiConvergence.Profile.Close.precI_iff`, `K3Atoms.QuasiConvergence.Profile.Close.prec_iff`, `K3Atoms.QuasiConvergence.Profile.Close.quasiConvergent_iff`, `K3Atoms.QuasiConvergence.Profile.Close.component_eq`, `K3Atoms.QuasiConvergence.Profile.Close.inducesSOD_iff`, `K3Atoms.QuasiConvergence.ofPath`, `K3Atoms.QuasiConvergence.tendsto_phiPlus_sub_of_edist`, `K3Atoms.QuasiConvergence.tendsto_phiMinus_sub_of_edist`, `K3Atoms.QuasiConvergence.tendsto_logMass_sub_log_norm_Z`, `K3Atoms.QuasiConvergence.close_ofPath_of_tendsto` | K3Atoms.QcPerturb, K3Atoms.QuasiConvergence | `qc_perturb`: Model on Tau Ceti stability conditions; the gluing map with [HLJR, Lemma 3.8] and the conclusions of [HLJR, Thm 3.15] are hypotheses (`Gluing`, `HLJRPath`); SODs are modelled as the data of [HLJR, Prop. 2.21] (`InducesSOD`); `φ⁺` stands for HLJR's average phase (`close_withPhase`). |
| l. 3152–3154 | 3152–3154 | `K3Atoms.QuasiConvergence.Profile.InducesSOD` | K3Atoms.QuasiConvergence |  |
| l. 3157–3160 | 3157–3160 | `K3Atoms.QcPerturb.Gluing.HLJRPath` | K3Atoms.QcPerturb |  |
| l. 3160–3161 | 3160–3161 | `K3Atoms.QcPerturb.edist_slicing_vadd` | K3Atoms.QcPerturb |  |
| l. 3160–3164 | 3160–3164 | `K3Atoms.QcPerturb.Gluing` | K3Atoms.QcPerturb |  |
| l. 3162–3164 | 3162–3164 | `K3Atoms.QcPerturb.Gluing.QcPerturbData.eventually_edist_eq` | K3Atoms.QcPerturb |  |
| l. 3163–3164 | 3163–3164 | `K3Atoms.QcPerturb.Gluing.QcPerturbData.tendsto_edist` | K3Atoms.QcPerturb |  |
| l. 3163–3175 | 3163–3175 | `K3Atoms.QuasiConvergence.close_ofPath_of_tendsto` | K3Atoms.QuasiConvergence |  |
| l. 3165–3166 | 3165–3166 | `K3Atoms.QuasiConvergence.Profile.Close`, `K3Atoms.QuasiConvergence.tendsto_phiPlus_sub_of_edist`, `K3Atoms.QuasiConvergence.tendsto_phiMinus_sub_of_edist` | K3Atoms.QuasiConvergence |  |
| l. 3165–3175 | 3165–3175 | `K3Atoms.QcPerturb.Gluing.QcPerturbData.close` | K3Atoms.QcPerturb |  |
| l. 3165–3176 | 3165–3176 | `K3Atoms.QuasiConvergence.Profile.Close.quasiConvergent_iff` | K3Atoms.QuasiConvergence |  |
| l. 3166–3167 | 3166–3167 | `K3Atoms.QuasiConvergence.Profile.LimitSemistable`, `K3Atoms.QuasiConvergence.limitSemistable_iff_of_phi`, `K3Atoms.QuasiConvergence.Profile.Close.limitSemistable_iff` | K3Atoms.QuasiConvergence |  |
| l. 3167–3168 | 3167–3168 | `K3Atoms.QuasiConvergence.Profile.IsLimitHN`, `K3Atoms.QuasiConvergence.Profile.Close.isLimitHN_iff` | K3Atoms.QuasiConvergence |  |
| l. 3168–3169 | 3168–3169 | `K3Atoms.QuasiConvergence.Profile.PrecI`, `K3Atoms.QuasiConvergence.Profile.Close.precI_iff` | K3Atoms.QuasiConvergence |  |
| l. 3170–3172 | 3170–3172 | `K3Atoms.QcPerturb.Gluing.HLJRPath` | K3Atoms.QcPerturb |  |
| l. 3170–3175 | 3170–3175 | `K3Atoms.QcPerturb.Gluing.QcPerturbData.tendsto_logMass_sub` | K3Atoms.QcPerturb |  |
| l. 3173–3175 | 3173–3175 | `K3Atoms.QuasiConvergence.tendsto_logMass_sub_log_norm_Z` | K3Atoms.QuasiConvergence |  |
| l. 3175–3176 | 3175–3176 | `K3Atoms.QuasiConvergence.Profile.MassCondition` | K3Atoms.QuasiConvergence |  |
| l. 3176–3177 | 3176–3177 | `K3Atoms.QuasiConvergence.Profile.Prec`, `K3Atoms.QuasiConvergence.Profile.Close.prec_iff` | K3Atoms.QuasiConvergence |  |
| l. 3177–3180 | 3177–3180 | `K3Atoms.QuasiConvergence.Profile.component`, `K3Atoms.QuasiConvergence.Profile.Close.component_eq`, `K3Atoms.QuasiConvergence.Profile.Close.inducesSOD_iff` | K3Atoms.QuasiConvergence |  |
| l. 3179–3180 | 3179–3180 | `K3Atoms.QcPerturb.Gluing.HLJRPath` | K3Atoms.QcPerturb |  |
| `prop:natural-tail` | 3183 | `K3Atoms.Gluing.EntryEnv.OrthHypLe`, `K3Atoms.Gluing.EntryEnv.entry_criterion_le`, `K3Atoms.Gluing.entry_orthLe_eventually`, `K3Atoms.NaturalTail.phase_bounded_of_exp`, `K3Atoms.NaturalTail.phase_linear_simple_asym`, `K3Atoms.NaturalTail.atomPath`, `K3Atoms.NaturalTail.atomPath_phiPlus`, `K3Atoms.NaturalTail.atomPath_phiMinus`, `K3Atoms.NaturalTail.atomPath_phi_bounded`, `K3Atoms.NaturalTail.GapsExceed`, `K3Atoms.NaturalTail.gaps_tendsto`, `K3Atoms.NaturalTail.gaps_eventually`, `K3Atoms.NaturalTail.fourfold_rates`, `K3Atoms.NaturalTail.threefold_rates`, `K3Atoms.NaturalTail.natural_tail_entry`, `K3Atoms.NaturalTail.natural_tail_orthLe`, `K3Atoms.NaturalTail.natural_tail_gluable`, `K3Atoms.NaturalTail.natural_tail_qc`, `K3Atoms.NaturalTail.fourfold_directions`, `K3Atoms.NaturalTail.threefold_directions` | K3Atoms.Gluing, K3Atoms.NaturalTail | `natural_tail_entry`: Model on Tau Ceti stability conditions; the exceptional phase rates are the hypothesis `hφ` (from `phase_linear_simple_asym` and eq. `eq:simple-asym`), and `τ₀`, `h̃` are parameters (BLMS, Lemma `lem:zero-sector`).; `natural_tail_qc`: Model on Tau Ceti stability conditions; the gluing map, [HLJR, Lemma 3.8] and the conclusions of [HLJR, Thm 3.15] are hypotheses (`K3Atoms.QcPerturb.Gluing`, `HLJRPath`), as is the continuity of the glued path ([CP, Thm 4.3]); the continuity of `g ↦ g • σᵢ` (the action of Bridgeland, Lemma 8.2) is proved (`K3Atoms.TauCeti.GL2PlusAction`). `zᵢ` is in Tau Ceti's parametrization `l = i z/π`. |
| l. 3230–3233 | 3230–3233 | `K3Atoms.NaturalTail.atomPath_phiPlus`, `K3Atoms.NaturalTail.atomPath_phiMinus` | K3Atoms.NaturalTail |  |
| l. 3233–3235 | 3233–3235 | `K3Atoms.NaturalTail.atomPath_phi_bounded` | K3Atoms.NaturalTail |  |
| l. 3239–3244 | 3239–3244 | `K3Atoms.NaturalTail.phase_bounded_of_exp`, `K3Atoms.NaturalTail.phase_linear_simple_asym` | K3Atoms.NaturalTail |  |
| l. 3249–3257 | 3249–3257 | `K3Atoms.NaturalTail.fourfold_rates` | K3Atoms.NaturalTail |  |
| l. 3249–3259 | 3249–3259 | `K3Atoms.NaturalTail.GapsExceed`, `K3Atoms.NaturalTail.gaps_tendsto` | K3Atoms.NaturalTail |  |
| l. 3257–3259 | 3257–3259 | `K3Atoms.NaturalTail.gaps_eventually` | K3Atoms.NaturalTail |  |
| l. 3261–3275 | 3261–3275 | `K3Atoms.Gluing.EntryEnv.OrthHypLe`, `K3Atoms.Gluing.EntryEnv.entry_criterion_le`, `K3Atoms.Gluing.entry_orthLe_eventually`, `K3Atoms.NaturalTail.natural_tail_orthLe` | K3Atoms.Gluing, K3Atoms.NaturalTail |  |
| l. 3283–3285 | 3283–3285 | `K3Atoms.NaturalTail.natural_tail_gluable` | K3Atoms.NaturalTail |  |
| l. 3298–3312 | 3298–3312 | `K3Atoms.NaturalTail.natural_tail_qc` | K3Atoms.NaturalTail | `natural_tail_qc`: Model on Tau Ceti stability conditions; the gluing map, [HLJR, Lemma 3.8] and the conclusions of [HLJR, Thm 3.15] are hypotheses (`K3Atoms.QcPerturb.Gluing`, `HLJRPath`), as is the continuity of the glued path ([CP, Thm 4.3]); the continuity of `g ↦ g • σᵢ` (the action of Bridgeland, Lemma 8.2) is proved (`K3Atoms.TauCeti.GL2PlusAction`). `zᵢ` is in Tau Ceti's parametrization `l = i z/π`. |
| l. 3305–3311 | 3305–3311 | `K3Atoms.NaturalTail.fourfold_directions` | K3Atoms.NaturalTail |  |
| l. 3314–3323 | 3314–3323 | `K3Atoms.NaturalTail.threefold_rates`, `K3Atoms.NaturalTail.threefold_directions` | K3Atoms.NaturalTail |  |
| `thm:entry` | 3326 | `K3Atoms.Gluing.entry_eventually`, `K3Atoms.Gluing.entry_eventually_linear`, `K3Atoms.Gluing.entry_orth_eventually`, `K3Atoms.Gluing.entry_decomp_eventually`, `K3Atoms.Gluing.entry_decomp_eventually_of_glue`, `K3Atoms.SectorialityLemma.entry_splitSectorial_eventually` | K3Atoms.Gluing, K3Atoms.SectorialityLemma | `entry_eventually_linear`: The `O(1)` bounds are required for all real `t`, not only as `t → ∞` (stronger than needed; harmless after changing the functions for small `t`). |
| l. 3351–3357 | 3351–3357 | `K3Atoms.Gluing.entry_eventually_linear` | K3Atoms.Gluing | `entry_eventually_linear`: The `O(1)` bounds are required for all real `t`, not only as `t → ∞` (stronger than needed; harmless after changing the functions for small `t`). |
| l. 3396–3402 | 3396–3402 | `K3Atoms.Gluing.entry_eventually` | K3Atoms.Gluing |  |

### 7.3 The cubic threefold

| Reference | v3 line | Lean declaration(s) | Module | Caveat |
|---|---|---|---|---|
| l. 3460–3463 | 3460–3463 | `K3Atoms.Centroid.f3`, `K3Atoms.Centroid.charpoly_threefold`, `K3Atoms.Centroid.hasEigenvalue_threefold_iff` | K3Atoms.Centroid | `charpoly_threefold`: Given the quantum-ring presentation quoted from [SS] (a definition here).; `hasEigenvalue_threefold_iff`: Given the quantum-ring presentation quoted from [SS] (a definition here). |
| l. 3461–3462 | 3461–3462 | `K3Atoms.Centroid.T_eq` | K3Atoms.Centroid |  |
| `lem:centroid` | 3474 | `K3Atoms.Centroid.u`, `K3Atoms.Centroid.slope`, `K3Atoms.Centroid.centroid_sum`, `K3Atoms.Centroid.slope_sum`, `K3Atoms.Centroid.centroid_strict`, `K3Atoms.Centroid.centroid_interior`, `K3Atoms.Centroid.threefold_slopes`, `K3Atoms.KrzSelection.atom_interior_of_centroid` | K3Atoms.Centroid, K3Atoms.KrzSelection |  |
| `prop:krz-selection` | 3500 | `K3Atoms.KrzSelection.strictMono_hit_zero`, `K3Atoms.KrzSelection.SelectionData`, `K3Atoms.KrzSelection.SelectionData.not_geometric`, `K3Atoms.KrzSelection.SelectionData.Kuz`, `K3Atoms.KrzSelection.SelectionData.KuzGluing`, `K3Atoms.KrzSelection.SelectionData.KuzGlued`, `K3Atoms.KrzSelection.SelectionData.not_kuzGluedConseq`, `K3Atoms.KrzSelection.SelectionData.not_kuzGlued`, `K3Atoms.KrzSelection.krz_selection_fourfold`, `K3Atoms.KrzSelection.krz_selection_threefold` | K3Atoms.KrzSelection |  |
| l. 3522–3524 | 3522–3524 | `K3Atoms.KrzSelection.sel_of_orth` | K3Atoms.KrzSelection |  |
| l. 3524–3532 | 3524–3532 | `K3Atoms.KrzSelection.SelectionData.Points`, `K3Atoms.KrzSelection.SelectionData.not_geometric` | K3Atoms.KrzSelection |  |
| l. 3534–3545 | 3534–3545 | `K3Atoms.KrzSelection.SelectionData.KuzGluedConseq` | K3Atoms.KrzSelection |  |
| l. 3534–3552 | 3534–3552 | `K3Atoms.KrzSelection.SelectionData.not_kuzGluedConseq` | K3Atoms.KrzSelection |  |
| l. 3538–3542 | 3538–3542 | `K3Atoms.KrzSelection.strictMono_hit_zero` | K3Atoms.KrzSelection |  |
| l. 3542–3545 | 3542–3545 | `K3Atoms.KrzSelection.SelectionData.KuzGlued.conseq` | K3Atoms.KrzSelection |  |
| l. 3543–3545 | 3543–3545 | `K3Atoms.Gluing.GluedHeart.ExactProj`, `K3Atoms.Gluing.GluedHeart.sub_mem_of_exactProj` | K3Atoms.Gluing |  |
| l. 3543–3546 | 3543–3546 | `K3Atoms.Gluing.GluedHeart.stableA_of_stableI`, `K3Atoms.Gluing.GluedHeart.stableA_iff_stableI_of_exactProj` | K3Atoms.Gluing |  |
| l. 3552–3554 | 3552–3554 | `K3Atoms.KrzSelection.ch_O3_not_mem_span` | K3Atoms.KrzSelection |  |
| l. 3554–3557 | 3554–3557 | `K3Atoms.KrzSelection.chi_Ku_diag`, `K3Atoms.KrzSelection.ku_no_exceptional_class`, `K3Atoms.KrzSelection.atom_no_exc_threefold` | K3Atoms.KrzSelection |  |
| l. 3556–3557 | 3556–3557 | `K3Atoms.KrzSelection.ch_O2_not_mem_span` | K3Atoms.KrzSelection |  |
| l. 3559–3564 | 3559–3564 | `K3Atoms.KrzSelection.atom_interior_of_centroid` | K3Atoms.KrzSelection |  |
| `lem:serre-rotation` | 3622 | `K3Atoms.Gluing.SerreRotation`, `K3Atoms.Gluing.SerreRotation.gluing_condition`, `K3Atoms.Reduction.GluedAt`, `K3Atoms.Reduction.Glued`, `K3Atoms.Reduction.glued_vadd_iff`, `K3Atoms.Reduction.SerreRotationData`, `K3Atoms.Reduction.SerreRotationData.hom_neg`, `K3Atoms.Reduction.SerreRotationData.toSerreRotation`, `K3Atoms.Reduction.SerreRotationData.gluing_condition`, `K3Atoms.Reduction.serre_rotation` | K3Atoms.Gluing, K3Atoms.Reduction | `serre_rotation`: Model on Tau Ceti stability conditions; "glued" is the Collins–Polishchuk condition (G1)–(G2) (`GluedAt`); the inputs named in the printed proof, and the facts about `⟨S(E)⟩` that make it a factor of a glued heart, are the fields of `SerreRotationData`. |
| l. 3634–3645 | 3634–3645 | `K3Atoms.Gluing.SerreRotation`, `K3Atoms.Reduction.GluedAt`, `K3Atoms.Reduction.SerreRotationData`, `K3Atoms.Reduction.SerreRotationData.toSerreRotation` | K3Atoms.Gluing, K3Atoms.Reduction |  |
| l. 3639–3640 | 3639–3640 | `K3Atoms.Reduction.SerreRotationData.hom_neg` | K3Atoms.Reduction |  |
| l. 3639–3645 | 3639–3645 | `K3Atoms.Gluing.SerreRotation.gluing_condition`, `K3Atoms.Reduction.SerreRotationData.gluing_condition` | K3Atoms.Gluing, K3Atoms.Reduction |  |
| l. 3672–3677 | 3672–3677 | `K3Atoms.DualSlicing.Slicing`, `K3Atoms.DualSlicing.Duality` | K3Atoms.DualSlicing |  |
| l. 3673–3674 | 3673–3674 | `K3Atoms.DualSlicing.Slicing.mem_dual_iff` | K3Atoms.DualSlicing |  |
| l. 3673–3675 | 3673–3675 | `K3Atoms.DualSlicing.Slicing.dual` | K3Atoms.DualSlicing |  |
| l. 3675–3677 | 3675–3677 | `K3Atoms.DualSlicing.Slicing.dual_stable_iff`, `K3Atoms.DualSlicing.Slicing.dual_geometric` | K3Atoms.DualSlicing |  |
| l. 3692–3695 | 3692–3695 | `K3Atoms.DualSlicing.Slicing.dual_heart` | K3Atoms.DualSlicing |  |
| l. 3695–3696 | 3695–3696 | `K3Atoms.DualSlicing.Slicing.homLeZero_dual` | K3Atoms.DualSlicing |  |
| `cor:threefold-reduction` | 3710 | `K3Atoms.Reduction.Twist`, `K3Atoms.Reduction.threefold_reduction` | K3Atoms.Reduction | `threefold_reduction`: Model on Tau Ceti stability conditions (see `serre_rotation`); [CP, Thm 3.6], `S(𝒪(1)) ≅ 𝒪(−1)[3]`, the inputs of Lemma `lem:serre-rotation` and the twist (`Twist`) are hypotheses. The rotation is `ψ − 1 = φ + 2`. |
| l. 3729–3731 | 3729–3731 | `K3Atoms.Reduction.Twist` | K3Atoms.Reduction |  |
| `cor:fourfold-reduction` | 3739 | `K3Atoms.Reduction.Coarsening`, `K3Atoms.Reduction.CPCoarsening`, `K3Atoms.Reduction.fourfold_reduction` | K3Atoms.Reduction | `fourfold_reduction`: Model on Tau Ceti stability conditions (see `serre_rotation`); [CP, Thm 3.6], the Serre functor value and the inputs of Lemma `lem:serre-rotation` are hypotheses. The rotation is `ψ − 1 = φ + 3`, `φ` the phase of `𝒪(−1)`. |
| l. 3750–3757 | 3750–3757 | `K3Atoms.Reduction.CPCoarsening` | K3Atoms.Reduction |  |
| l. 3895–3903 | 3895–3903 | `K3Atoms.GluedGeometric.TwoBlock` | K3Atoms.GluedGeometric |  |
| l. 3903 | 3903 | `K3Atoms.GluedGeometric.TwoBlock.Z` | K3Atoms.GluedGeometric |  |
| `lem:glued-geometric` | 3905 | `K3Atoms.GluedGeometric.TwoBlock.Hyp`, `K3Atoms.GluedGeometric.TwoBlock.glued_geometric` | K3Atoms.GluedGeometric |  |
| l. 3924 | 3924 | `K3Atoms.GluedGeometric.TwoBlock.phase_between` | K3Atoms.GluedGeometric |  |
| `thm:G3` | 3936 | `K3Atoms.G3Inequalities.Region` | K3Atoms.G3Inequalities |  |
| l. 3940–3941 | 3940–3941 | `K3Atoms.G3Inequalities.Region` | K3Atoms.G3Inequalities |  |
| l. 3961–3964 | 3961–3964 | `K3Atoms.G3Inequalities.nu` | K3Atoms.G3Inequalities |  |
| l. 3966–3970 | 3966–3970 | `K3Atoms.G3Inequalities.nu_O_pos` | K3Atoms.G3Inequalities |  |
| l. 3967–3968 | 3967–3968 | `K3Atoms.G3Inequalities.nu_O` | K3Atoms.G3Inequalities |  |
| l. 3970–3971 | 3970–3971 | `K3Atoms.G3Inequalities.EOmega_eq`, `K3Atoms.G3Inequalities.EOmega_data` | K3Atoms.G3Inequalities | `EOmega_data`: Arithmetic on the values `(4, −1, −1/2)` as written (not derived from `EOmega_eq`). |
| l. 3972–3976 | 3972–3976 | `K3Atoms.G3Inequalities.mu_sub_le` | K3Atoms.G3Inequalities | `mu_sub_le`: `c₁(J) < 0` is a hypothesis; that `c₁(J) ≥ 0` is impossible (Bott vanishing for `Ω^j_{ℙ⁴}(j)\|_Y` and the restriction sequence) is a cited input, not formalised. |
| l. 3977–3978 | 3977–3978 | `K3Atoms.G3Inequalities.nu_E`, `K3Atoms.G3Inequalities.nu_E_neg` | K3Atoms.G3Inequalities |  |
| l. 3986–3988 | 3986–3988 | `K3Atoms.G3Inequalities.mu_F_le` | K3Atoms.G3Inequalities |  |
| l. 3989–3991 | 3989–3991 | `K3Atoms.G3Inequalities.ms20_bound` | K3Atoms.G3Inequalities |  |
| l. 3993–3995 | 3993–3995 | `K3Atoms.G3Inequalities.centre`, `K3Atoms.G3Inequalities.wall_centre` | K3Atoms.G3Inequalities |  |
| l. 3993–3996 | 3993–3996 | `K3Atoms.G3Inequalities.wall_on_circle` | K3Atoms.G3Inequalities |  |
| l. 3996–3997 | 3996–3997 | `K3Atoms.G3Inequalities.wall_radius` | K3Atoms.G3Inequalities |  |
| l. 4012–4015 | 4012–4015 | `K3Atoms.G3Inequalities.pos_quadratic`, `K3Atoms.G3Inequalities.ZFP_injective` | K3Atoms.G3Inequalities |  |
| l. 4020–4022 | 4020–4022 | `K3Atoms.G3Inequalities.Ky_data` | K3Atoms.G3Inequalities |  |
| l. 4023–4024 | 4023–4024 | `K3Atoms.G3Inequalities.ZFP`, `K3Atoms.G3Inequalities.imZ_Ky1` | K3Atoms.G3Inequalities |  |
| l. 4023–4026 | 4023–4026 | `K3Atoms.G3Inequalities.imZ_Ky1_pos` | K3Atoms.G3Inequalities |  |
| l. 4065–4068 | 4065–4068 | `K3Atoms.CubicKTheory.iotaO` | K3Atoms.CubicKTheory |  |
| l. 4108 | 4108 | `K3Atoms.CubicKTheory.chi_FL_O` | K3Atoms.CubicKTheory |  |
| l. 4110–4112 | 4110–4112 | `K3Atoms.CubicKTheory.charge_PL` | K3Atoms.CubicKTheory |  |

## 8 The coupled case: $A_2$, the deformed cubic oscillator, and Painlev\'e I

### 8.1 The $A_2$ BPS structure and its chambers

| Reference | v3 line | Lean declaration(s) | Module | Caveat |
|---|---|---|---|---|
| l. 4225–4232 | 4225–4232 | `K3Atoms.CentralCharge.γ₁`, `K3Atoms.CentralCharge.γ₂` | K3Atoms.CentralCharge |  |
| l. 4231–4232 | 4231–4232 | `K3Atoms.CentralCharge.pair_γ₁_γ₂`, `K3Atoms.DetJumps.Γ`, `K3Atoms.Pentagon.pair` | K3Atoms.CentralCharge, K3Atoms.ConjJumps, K3Atoms.Pentagon |  |
| l. 4234–4239 | 4234–4239 | `K3Atoms.CentralCharge.centralChargeFam_add` | K3Atoms.CentralCharge |  |
| l. 4234–4248 | 4234–4248 | `K3Atoms.CentralCharge.BPSStructure`, `K3Atoms.CentralCharge.twoState`, `K3Atoms.CentralCharge.threeState`, `K3Atoms.CentralCharge.sliceBPS` | K3Atoms.CentralCharge |  |
| l. 4254 | 4254 | `K3Atoms.QuantumPeriods.cubic` | K3Atoms.QuantumPeriods |  |
| `eq:periods` | 4258 | `K3Atoms.CentralCharge.centralCharge`, `K3Atoms.CentralCharge.centralChargeFam`, `K3Atoms.CentralCharge.centralChargeFam_base`, `K3Atoms.CentralCharge.central_charge_cubic` | K3Atoms.CentralCharge | `central_charge_cubic`: Explicit cycles (circles around two pairs of roots); that they form a basis of `H₁(E_{a,b})` is not formalised. The order `γ₁ ↦ γ_B` gives the `+` sign of eq. `eq:app-symp`; `γ₁ ↦ γ_A` gives `−`. Total differentials at the base point. |
| l. 4263 | 4263 | `K3Atoms.QuantumPeriods.disc` | K3Atoms.QuantumPeriods |  |
| l. 4274–4276 | 4274–4276 | `K3Atoms.CentralCharge.twoState`, `K3Atoms.DetJumps.omegaTwo` | K3Atoms.CentralCharge, K3Atoms.ConjJumps |  |
| l. 4274–4278 | 4274–4278 | `K3Atoms.CentralCharge.sliceBPS` | K3Atoms.CentralCharge |  |
| l. 4276–4278 | 4276–4278 | `K3Atoms.CentralCharge.threeState` | K3Atoms.CentralCharge |  |
| l. 4277–4278 | 4277–4278 | `K3Atoms.DetJumps.omegaThree` | K3Atoms.ConjJumps |  |
| l. 4281–4286 | 4281–4286 | `K3Atoms.Pentagon.xv` | K3Atoms.Pentagon |  |
| `eq:pentagon` | 4287 | `K3Atoms.DetJumps.pentagon_factors`, `K3Atoms.Pentagon.pentagon`, `K3Atoms.Pentagon.pentagon_generic` | K3Atoms.ConjJumps, K3Atoms.Pentagon |  |
| `eq:beta-period` | 4305 | `K3Atoms.DetLG.two_integral_beta_sqrt`, `K3Atoms.StripContour.beta_eq` | K3Atoms.DetLGBeta, K3Atoms.StripContour |  |

### 8.3 The Bridgeland--Masoero deformation

| Reference | v3 line | Lean declaration(s) | Module | Caveat |
|---|---|---|---|---|
| `eq:jump` | 4357 | `K3Atoms.DetJumps.xv_U`, `K3Atoms.DetJumps.conj_jump_eq_U`, `K3Atoms.Pentagon.U` | K3Atoms.ConjJumps, K3Atoms.Pentagon |  |
| `lem:apparent` | 4391 | `K3Atoms.WKBAlgebra.apparent_obstruction`, `K3Atoms.WKBAlgebra.apparent_iff` | K3Atoms.WKBAlgebra |  |
| `eq:PIflow` | 4432 | `K3Atoms.WKBAlgebra.PIflow_conserved`, `K3Atoms.WKBAlgebra.PIflow_second_order` | K3Atoms.WKBAlgebra |  |
| l. 4437–4438 | 4437–4438 | `K3Atoms.WKBAlgebra.PIflow_conserved` | K3Atoms.WKBAlgebra |  |
| l. 4438–4440 | 4438–4440 | `K3Atoms.WKBAlgebra.PIflow_second_order` | K3Atoms.WKBAlgebra |  |

## 9 The determinant line at $A_2$: corrections, divisor, and normalisation

| Reference | v3 line | Lean declaration(s) | Module | Caveat |
|---|---|---|---|---|
| l. 4668–4674 | 4668–4674 | `K3Atoms.HWKB.WKBLead.logD_lead`, `K3Atoms.HWKB.HypWKB.logD_expansion` | K3Atoms.HWKBConsequences |  |

### 9.1 Quantum periods and the first $\hb$-correction

| Reference | v3 line | Lean declaration(s) | Module | Caveat |
|---|---|---|---|---|
| l. 4704–4706 | 4704–4706 | `K3Atoms.QuantumPeriods.wkb_riccati_0`, `K3Atoms.QuantumPeriods.wkb_riccati_1` | K3Atoms.QuantumPeriods |  |
| l. 4704–4710 | 4704–4710 | `K3Atoms.QuantumPeriods.riccati_N2`, `K3Atoms.QuantumPeriods.wkb_riccati_2` | K3Atoms.QuantumPeriods |  |
| l. 4706 | 4706 | `K3Atoms.QuantumPeriods.N1_eq` | K3Atoms.QuantumPeriods |  |
| l. 4707–4710 | 4707–4710 | `K3Atoms.PeriodLink.s2_eq`, `K3Atoms.QuantumPeriods.N2_eq_paper` | K3Atoms.PeriodLink, K3Atoms.QuantumPeriods |  |
| l. 4712–4714 | 4712–4714 | `K3Atoms.PeriodLink.Z0` | K3Atoms.PeriodLink |  |
| l. 4713–4714 | 4713–4714 | `K3Atoms.PeriodLink.perZ2` | K3Atoms.PeriodLink |  |
| l. 4724–4725 | 4724–4725 | `K3Atoms.PeriodLink.perA`, `K3Atoms.PeriodLink.perB` | K3Atoms.PeriodLink |  |
| `eq:det-Z2red` | 4728 | `K3Atoms.PeriodLink.Z2red_paper`, `K3Atoms.PeriodLink.Z2red_paper_AB`, `K3Atoms.Periods.Z2_exact_form_C`, `K3Atoms.Periods.Z2_period`, `K3Atoms.QuantumPeriods.alpha2`, `K3Atoms.QuantumPeriods.beta2`, `K3Atoms.QuantumPeriods.Z2_certificate`, `K3Atoms.QuantumPeriods.Z2_exact_form`, `K3Atoms.RealPeriods.CycleData.Z2red`, `K3Atoms.RealPeriods.Z2red_A`, `K3Atoms.RealPeriods.Z2red_B` | K3Atoms.PeriodLink, K3Atoms.Periods, K3Atoms.QuantumPeriods, K3Atoms.RealPeriods |  |
| l. 4733 | 4733 | `K3Atoms.PeriodLink.hasDerivAt_Z0_b`, `K3Atoms.PeriodLink.hasDerivAt_Z0_a`, `K3Atoms.PeriodLink.two_deriv_Z0`, `K3Atoms.PeriodLink.hasFDerivAt_Z0` | K3Atoms.PeriodLink | `hasDerivAt_Z0_b`: Partial derivative at the base point (the total differential is `hasFDerivAt_Z0`). `a, b` label the base point; no hypothesis `Q = x³ + ax + b`.; `hasDerivAt_Z0_a`: Partial derivative at the base point (the total differential is `hasFDerivAt_Z0`). `a, b` label the base point; no hypothesis `Q = x³ + ax + b`.; `two_deriv_Z0`: Partial derivatives at the base point (the total differential is `hasFDerivAt_Z0`). `a, b` label the base point; no hypothesis `Q = x³ + ax + b`.; `hasFDerivAt_Z0`: At the base point `(a, b)` (the only point where `Z0`, built from a principal root, is claimed to be the period); `a, b` label the base point, no hypothesis `Q = x³ + ax + b`. |
| l. 4735–4738 | 4735–4738 | `K3Atoms.Periods.Z2_exact_form_C`, `K3Atoms.Periods.Z4_exact_form_C`, `K3Atoms.Periods.Z4_period`, `K3Atoms.QuantumPeriods.Z2_certificate`, `K3Atoms.QuantumPeriods.Z4_certificate`, `K3Atoms.QuantumPeriods.Z2_exact_form`, `K3Atoms.QuantumPeriods.Z4_exact_form`, `K3Atoms.RealPeriods.CycleData.Z4red`, `K3Atoms.RealPeriods.Z4red_AB` | K3Atoms.Periods, K3Atoms.QuantumPeriods, K3Atoms.RealPeriods |  |
| l. 4738–4740 | 4738–4740 | `K3Atoms.QuantumPeriods.riccati_N3`, `K3Atoms.QuantumPeriods.riccati_N4`, `K3Atoms.QuantumPeriods.gd_unique_Z2`, `K3Atoms.QuantumPeriods.gd_unique_Z4`, `K3Atoms.QuantumPeriods.Z2_coeffs_unique`, `K3Atoms.QuantumPeriods.wkb_riccati_3`, `K3Atoms.QuantumPeriods.wkb_riccati_4` | K3Atoms.QuantumPeriods |  |
| l. 4740–4746 | 4740–4746 | `K3Atoms.PeriodLink.cycleA_collapse`, `K3Atoms.PeriodLink.cycleB_collapse`, `K3Atoms.PeriodLink.Z2red_paper_AB`, `K3Atoms.PeriodLink.periods_AB_real`, `K3Atoms.RealPeriods.CycleData`, `K3Atoms.RealPeriods.CycleData.branch`, `K3Atoms.RealPeriods.CycleData.circle`, `K3Atoms.RealPeriods.cycleA`, `K3Atoms.RealPeriods.cycleB`, `K3Atoms.RealPeriods.Z2red_A`, `K3Atoms.RealPeriods.Z2red_B` | K3Atoms.PeriodLink, K3Atoms.RealPeriods |  |
| l. 4746–4747 | 4746–4747 | `K3Atoms.PeriodLink.two_deriv_Z0` | K3Atoms.PeriodLink | `two_deriv_Z0`: Partial derivatives at the base point (the total differential is `hasFDerivAt_Z0`). `a, b` label the base point; no hypothesis `Q = x³ + ax + b`. |
| `rem:det-poisson` | 4752 | `K3Atoms.WKBAlgebra.poisson_form` | K3Atoms.WKBAlgebra |  |
| `eq:det-Z2` | 4756 | `K3Atoms.WKBAlgebra.poisson_form_algebra`, `K3Atoms.WKBAlgebra.poisson_form` | K3Atoms.WKBAlgebra |  |
| `eq:det-dict2` | 4770 | `K3Atoms.DetJumps.qpTail`, `K3Atoms.DetJumps.DetJumpData.detSeries`, `K3Atoms.DetJumps.DetJumpData.logD`, `K3Atoms.HWKB.WKBLead.dict2`, `K3Atoms.HWKB.WKBLead.logD_lead`, `K3Atoms.HWKB.HypWKB.dict2`, `K3Atoms.HWKB.HypWKB.logD_expansion` | K3Atoms.ConjJumps, K3Atoms.HWKBConsequences |  |
| l. 4796 | 4796 | `K3Atoms.Periods.Z2_slice_period`, `K3Atoms.Periods.Z4_slice_period`, `K3Atoms.QuantumPeriods.Z2_symmetric_slice` | K3Atoms.Periods, K3Atoms.QuantumPeriods |  |
| l. 4808–4812 | 4808–4812 | `K3Atoms.SliceBetaPeriods.gammaMinus_periods`, `K3Atoms.SliceBetaPeriods.K2_eq` | K3Atoms.SliceBetaPeriods |  |
| `rem:det-joyce` | 4836 | `K3Atoms.DetJumps.joyce_coeffs`, `K3Atoms.DetJumps.joyce_pairing_inverse` | K3Atoms.ConjJumps |  |
| l. 4839–4849 | 4839–4849 | `K3Atoms.DetAmbiguity.det_ambiguity_quotient` | K3Atoms.DetAmbiguity |  |
| l. 4840–4843 | 4840–4843 | `K3Atoms.DetAmbiguity.eq_exp_polynomial_of_mul`, `K3Atoms.DetAmbiguity.eq_exp_polynomial_of_mul` | K3Atoms.DetAmbiguity |  |

### 9.2 All orders: exactness of the corrections and the divisor current

| Reference | v3 line | Lean declaration(s) | Module | Caveat |
|---|---|---|---|---|
| `prop:det-allorders` | 4862 | `K3Atoms.DetJumps.DetJumpData.vorosSeries` | K3Atoms.ConjJumps |  |
| `cor:det-flat` | 4887 | `K3Atoms.DetJumps.DetJumpData.detSeries` | K3Atoms.ConjJumps |  |
| l. 4895–4896 | 4895–4896 | `K3Atoms.DetHadamard.hasDerivAt_zetaDet_zero` | K3Atoms.DetHadamard |  |
| l. 4906–4907 | 4906–4907 | `K3Atoms.DetHadamard.kappa0`, `K3Atoms.DetHadamard.kappa1` | K3Atoms.DetHadamard |  |

### 9.3 The elementary factors

| Reference | v3 line | Lean declaration(s) | Module | Caveat |
|---|---|---|---|---|
| `lem:det-ambiguity` | 4949 | `K3Atoms.DetAmbiguity.det_ambiguity` | K3Atoms.DetAmbiguity | `det_ambiguity`: Same zero divisor is modelled as `F = H * G` with `H` holomorphic and zero-free on `ℂ²` (equivalent for `G ≢ 0`; cited, not proved). The orders are those of the slices; "locally uniformly in the other variable" is not used, and any orders `< 2` in `a`, `< 1` in `b` suffice (`det_ambiguity_of_lt`). |
| l. 4988–4994 | 4988–4994 | `K3Atoms.HWKB.exists_zetaContinuation_of_wkb`, `K3Atoms.HWKB.det_log2_golden_of_wkb`, `K3Atoms.HWKB.det_log2_golden_of_lead`, `K3Atoms.VorosContinuation.zetaContinuationOfLogCanonProd`, `K3Atoms.VorosContinuation.exists_zetaContinuation_of_logCanonProd` | K3Atoms.HWKBVorosNoCont, K3Atoms.VorosContinuation | `exists_zetaContinuation_of_wkb`: only the first-order remainder of the WKB expansion is used, so only the first pole `5/4` of the paper's `5/4 − 5k/2` is reached; the sector hypothesis on the zeros is added.; `det_log2_golden_of_wkb`: the sector hypothesis on the zeros is added; of `(H_WKB)` (as in `HypWKB`) only the decomposition `D = e^{F + w}`, `\|e^w\| = 2` and the first-order remainder of the expansion are used.; `det_log2_golden_of_lead`: the sector hypothesis on the zeros is added; `(H_WKB)` only at leading order on the positive axis (`WKBLead`), taken as a hypothesis (v3 proves it, Theorem `thm:det-lg`).; `zetaContinuationOfLogCanonProd`: only the expansion to first order (a power remainder) is used, so only the first pole `5/4` of the paper's `5/4 − 5k/2` is reached; the sector hypothesis on the zeros is added.; `exists_zetaContinuation_of_logCanonProd`: only the first pole `5/4` is reached (first-order expansion); the sector hypothesis on the zeros is added. |
| l. 4988–4999 | 4988–4999 | `K3Atoms.HWKB.voros_of_wkb`, `K3Atoms.HWKB.DetAsympBase.ofVoros`, `K3Atoms.HWKB.DetAsymp.ofWKBLead`, `K3Atoms.HWKB.DetAsymp.ofWKB`, `K3Atoms.VorosDictionary.voros_dictionary` | K3Atoms.HWKBVoros, K3Atoms.VorosDictionary | `voros_of_wkb`: the continuation of `ζ_D` and the sector hypothesis are inputs, as for `voros_dictionary`; the WKB form of `D` enters only at leading order.; `ofVoros`: the continuation of `ζ_D` to `voroStrip` and the sector hypothesis are inputs, as for `voros_log_canonical`; the expansion `h` is an input here (derived from `(H_WKB)` in `DetAsymp.ofWKB`).; `voros_dictionary`: the continuation of `ζ_D` to `voroStrip` and its regularity at `0` and `1` are inputs (`C`, `hW`), and the sector hypothesis on the zeros is added; the paper also derives the continuation from the expansion (not formalized). |
| `eq:det-zeta0` | 4994 | `K3Atoms.HWKB.WKBLead.det_zeta0_wkb`, `K3Atoms.HWKB.HypWKB.det_zeta0_wkb`, `K3Atoms.HWKB.det_log2_golden_of_wkb`, `K3Atoms.DetLG.det_log2_golden_of_lg`, `K3Atoms.DetLG.det_log2_golden_of_liouville`, `K3Atoms.DetLG.det_log2_golden_of_recessive'`, `K3Atoms.DetLG.det_log2_golden_of_lg_no_sec`, `K3Atoms.DetLG.det_log2_golden_of_liouvilleData`, `K3Atoms.DetLG.det_log2_golden_of_recessive`, `K3Atoms.HWKB.det_zeta0_base`, `K3Atoms.HWKB.det_zeta0`, `K3Atoms.HWKB.det_log2_golden_of_zeros_lead`, `K3Atoms.HWKB.det_log2_golden_of_zeros`, `K3Atoms.HWKB.det_log2_golden_of_lead` | K3Atoms.HWKB, K3Atoms.HWKBVorosNoCont, K3Atoms.DetLG, K3Atoms.DetLGMain, K3Atoms.DetLGSector, K3Atoms.DetLGStrip, K3Atoms.DetLGUnique, K3Atoms.HWKBVoros | `det_log2_golden_of_wkb`: the sector hypothesis on the zeros is added; of `(H_WKB)` (as in `HypWKB`) only the decomposition `D = e^{F + w}`, `\|e^w\| = 2` and the first-order remainder of the expansion are used.; `det_log2_golden_of_lg`: `(H_WKB)` is replaced by `VolterraLG` and `LiouvilleNormalForm`, as in v3; the sector hypothesis on the zeros is added, as in `det_log2_golden_of_lead`.; `det_log2_golden_of_liouville`: the first upload of v3 assumed (H_WKB); here its leading-order content is derived from the Liouville normal form of `D`, the geometric input of the v3 proof of Theorem `thm:det-lg`.; `det_log2_golden_of_recessive'`: as `det_log2_golden_of_liouville`, with the weaker input `RecessiveNormalForm D`.; `det_log2_golden_of_lg_no_sec`: `(H_WKB)` is replaced by `VolterraLG` and `LiouvilleNormalForm`, as in v3; no sector hypothesis on the zeros beyond the branch condition `arg λ < 3π/5` of the zero data.; `det_log2_golden_of_liouvilleData`: the first upload of v3 assumed (H_WKB); here its leading-order content is derived from `LiouvilleData D`, the geometric input of the v3 proof of Theorem `thm:det-lg`.; `det_log2_golden_of_recessive`: `(H_WKB)` is replaced by `VolterraLG` and `RecessiveNormalForm`, as in v3; no sector hypothesis on the zeros beyond the branch condition `arg λ < 3π/5` of the zero data.; `det_zeta0`: Given the abstract `Hyp` (near repackaging); the faithful version from `HypWKB` is `HypWKB.det_zeta0_wkb`.; `det_log2_golden_of_zeros_lead`: the continuation of `ζ_D` (with `0`, `1` regular) and the sector hypothesis are inputs; `(H_WKB)` only at leading order on the positive axis (`WKBLead`), a theorem of classical asymptotics in the paper's setting, taken as a hypothesis.; `det_log2_golden_of_zeros`: the continuation of `ζ_D` (with `0`, `1` regular) and the sector hypothesis are inputs; `(H_WKB)` as in `HypWKB`.; `det_log2_golden_of_lead`: the sector hypothesis on the zeros is added; `(H_WKB)` only at leading order on the positive axis (`WKBLead`), taken as a hypothesis (v3 proves it, Theorem `thm:det-lg`). |
| l. 4997–4999 | 4997–4999 | `K3Atoms.HWKB.DetAsympBase.ofVoros_coeffs`, `K3Atoms.HWKB.DetAsymp.ofVoros`, `K3Atoms.VorosDictionary.voros_log_canonical` | K3Atoms.HWKBVoros, K3Atoms.VorosDictionary | `voros_log_canonical`: as for `voros_dictionary`; the constant term is `0` for the pinned branch `voroLog` (for another branch of `log Δ_ζ` it is in `2πiℤ`). |
| `eq:det-zetanorm` | 5022 | `K3Atoms.DetHadamard.canonProd`, `K3Atoms.DetHadamard.zetaDet`, `K3Atoms.DetHadamard.zetaDet_zero`, `K3Atoms.DetHadamard.analyticOrderAt_zetaDet`, `K3Atoms.DetHadamard.hadamard_of_zeroData`, `K3Atoms.HWKB.DetDataCore`, `K3Atoms.HWKB.DetDataBase.ofZeroData`, `K3Atoms.HWKB.DetDataBase.ofZeroFamily`, `K3Atoms.HWKB.DetAsympCore`, `K3Atoms.HWKB.DetAsympBase.ofZeroData`, `K3Atoms.HWKB.DetAsympBase.ofZeroFamily`, `K3Atoms.HWKB.DetAsymp.ofVoros`, `K3Atoms.VorosSum.exp_voroLog`, `K3Atoms.VorosZetaReg.shiftZeta`, `K3Atoms.VorosZetaReg.regCont_eq_shiftZeta`, `K3Atoms.VorosZetaReg.zetaDet_eq_exp_neg_deriv_regCont`, `K3Atoms.VorosZetaReg.zetaDet_eq_exp_neg_deriv_of_eqOn`, `K3Atoms.ZetaSign.canonProd`, `K3Atoms.ZetaSign.detZeta`, `K3Atoms.ZetaSign.prod_eq_zetanorm`, `K3Atoms.ZetaSign.detZeta_eq_prod`, `K3Atoms.ZetaSign.detZeta_eq` | K3Atoms.DetHadamard, K3Atoms.HWKB, K3Atoms.HWKBVoros, K3Atoms.VorosSum, K3Atoms.VorosZetaReg, K3Atoms.ZetaSign | `zetaDet_eq_exp_neg_deriv_regCont`: proved on the positive axis `a ≥ 0` (the paper states it for the determinant as a function of `a`); the sector hypothesis on the zeros is added (for `exp_voroLog`).; `zetaDet_eq_exp_neg_deriv_of_eqOn`: as for `zetaDet_eq_exp_neg_deriv_regCont` (positive axis, sector hypothesis). |
| l. 5029–5031 | 5029–5031 | `K3Atoms.ZetaSign.logDeriv_canonProd_zero`, `K3Atoms.ZetaSign.logDeriv_zetanorm_zero` | K3Atoms.ZetaSign |  |
| l. 5029–5032 | 5029–5032 | `K3Atoms.ZetaSign.detZeta_eq` | K3Atoms.ZetaSign |  |
| `eq:det-kappa` | 5034 | `K3Atoms.DetHadamard.exists_hadamard_zetaDet`, `K3Atoms.DetHadamard.hadamard_kappa`, `K3Atoms.DetHadamard.hadamard_of_zeroData`, `K3Atoms.HWKB.DetDataBase`, `K3Atoms.HWKB.DetDataCore`, `K3Atoms.HWKB.DetDataBase.ofZeroData`, `K3Atoms.HWKB.DetData`, `K3Atoms.HWKB.DetDataBase.ofZeroFamily`, `K3Atoms.HWKB.DetAsympBase`, `K3Atoms.HWKB.DetAsympCore`, `K3Atoms.HWKB.DetAsympBase.ofZeroData`, `K3Atoms.HWKB.DetAsymp`, `K3Atoms.HWKB.DetAsympBase.ofZeroFamily`, `K3Atoms.HWKB.DetAsymp.ofVoros` | K3Atoms.DetHadamard, K3Atoms.HWKB, K3Atoms.HWKBVoros |  |
| l. 5043–5045 | 5043–5045 | `K3Atoms.HWKB.zetaScaled` | K3Atoms.HWKB |  |
| `eq:det-anomaly` | 5047 | `K3Atoms.HWKB.WKBLead.det_anomaly_vanishes_wkb`, `K3Atoms.HWKB.HypWKB.det_anomaly_vanishes_wkb`, `K3Atoms.HWKB.det_anomaly`, `K3Atoms.HWKB.det_anomaly_vanishes` | K3Atoms.HWKB | `det_anomaly_vanishes`: Given the abstract `Hyp` (near repackaging); the faithful version from `HypWKB` is `HypWKB.det_anomaly_vanishes_wkb`. |
| `prop:det-elem` | 5088 | `K3Atoms.SpecialValues.sum_omega_pow` | K3Atoms.SpecialValues |  |

### 9.4 Numerical verification on the symmetric slice

| Reference | v3 line | Lean declaration(s) | Module | Caveat |
|---|---|---|---|---|
| l. 5142–5144 | 5142–5144 | `K3Atoms.GammaValues.y00`, `K3Atoms.GammaValues.y01` | K3Atoms.GammaValues |  |
| l. 5255 | 5255 | `K3Atoms.SpecialValues.norm_adjacent_wronskian` | K3Atoms.SpecialValues |  |
| l. 5258–5262 | 5258–5262 | `K3Atoms.Periods.Z4_exact_form_C`, `K3Atoms.Periods.Z4_period`, `K3Atoms.QuantumPeriods.alpha4`, `K3Atoms.QuantumPeriods.beta4`, `K3Atoms.QuantumPeriods.Z4_certificate`, `K3Atoms.QuantumPeriods.Z4_exact_form` | K3Atoms.Periods, K3Atoms.QuantumPeriods |  |
| l. 5259 | 5259 | `K3Atoms.DetTwoRay.indicator_twoRayProduct_zero`, `K3Atoms.DetTwoRay.det_tworay_values` | K3Atoms.DetTwoRay |  |
| l. 5263–5265 | 5263–5265 | `K3Atoms.QuantumPeriods.alpha4IMS` | K3Atoms.QuantumPeriods |  |
| l. 5263–5271 | 5263–5271 | `K3Atoms.DetTwoRay.single_ray` | K3Atoms.DetTwoRay |  |
| l. 5268–5271 | 5268–5271 | `K3Atoms.QuantumPeriods.gd_unique_Z4`, `K3Atoms.QuantumPeriods.Z4_coeffs_unique`, `K3Atoms.QuantumPeriods.Z4_no_certificate_2467` | K3Atoms.QuantumPeriods |  |
| l. 5271–5272 | 5271–5272 | `K3Atoms.DetTwoRay.prefactor_eq` | K3Atoms.DetTwoRay |  |
| l. 5271–5286 | 5271–5286 | `K3Atoms.DetTwoRay.rayIndicator_add_eq_threeArc`, `K3Atoms.DetTwoRay.indicator_twoRayProduct_of_off_rays`, `K3Atoms.DetTwoRay.det_tworay` | K3Atoms.DetTwoRay | `indicator_twoRayProduct_of_off_rays`: The formula off the two zero rays, by the off-ray single-ray theorem alone; the full lemma (completely regular growth, all `θ`, including `h(π) = β`) is `det_tworay`. |
| l. 5272–5273 | 5272–5273 | `K3Atoms.QuantumPeriods.Z4_symmetric_slice` | K3Atoms.QuantumPeriods |  |
| l. 5272–5274 | 5272–5274 | `K3Atoms.Periods.Z2_slice_period`, `K3Atoms.Periods.Z4_slice_period`, `K3Atoms.QuantumPeriods.Z2_symmetric_slice` | K3Atoms.Periods, K3Atoms.QuantumPeriods |  |
| l. 5272–5277 | 5272–5277 | `K3Atoms.SliceBetaPeriods.gammaMinus_periods`, `K3Atoms.SliceBetaPeriods.K4_eq` | K3Atoms.SliceBetaPeriods |  |
| l. 5273–5285 | 5273–5285 | `K3Atoms.DetTwoRay.rayIndicator_pi_of_mem_Icc_zero_pi`, `K3Atoms.DetTwoRay.rayIndicator_pi_of_mem_Icc_pi_two_pi`, `K3Atoms.DetTwoRay.rayIndicator_three_pi_div_five_of_mem_Icc_zero`, `K3Atoms.DetTwoRay.rayIndicator_three_pi_div_five_of_mem_Icc` | K3Atoms.DetTwoRay |  |
| l. 5280–5283 | 5280–5283 | `K3Atoms.QuantumPeriodsHigher.riccati_NS1`, `K3Atoms.QuantumPeriodsHigher.riccati_NS2`, `K3Atoms.QuantumPeriodsHigher.riccati_NS3`, `K3Atoms.QuantumPeriodsHigher.riccati_NS4`, `K3Atoms.QuantumPeriodsHigher.riccati_NS5`, `K3Atoms.QuantumPeriodsHigher.riccati_NS6`, `K3Atoms.QuantumPeriodsHigher.riccati_NS7`, `K3Atoms.QuantumPeriodsHigher.riccati_NS8`, `K3Atoms.QuantumPeriodsHigher.riccati_NS9`, `K3Atoms.QuantumPeriodsHigher.riccati_NS10`, `K3Atoms.QuantumPeriodsHigher.riccati_NS11`, `K3Atoms.QuantumPeriodsHigher.riccati_NS12`, `K3Atoms.QuantumPeriodsHigher.riccati_NS13`, `K3Atoms.QuantumPeriodsHigher.riccati_NS14`, `K3Atoms.QuantumPeriodsHigher.riccati_NS15`, `K3Atoms.QuantumPeriodsHigher.riccati_NS16`, `K3Atoms.QuantumPeriodsHigher.riccati_slice` | K3Atoms.QuantumPeriodsHigher |  |
| l. 5280–5285 | 5280–5285 | `K3Atoms.QuantumPeriodsHigher.Z6_slice_certificate`, `K3Atoms.QuantumPeriodsHigher.Z8_slice_certificate`, `K3Atoms.QuantumPeriodsHigher.Z6_slice_period`, `K3Atoms.QuantumPeriodsHigher.Z8_slice_period`, `K3Atoms.SliceBetaPeriods.K2_eq`, `K3Atoms.SliceBetaPeriods.K4_eq`, `K3Atoms.SliceBetaPeriods.K6_eq`, `K3Atoms.SliceBetaPeriods.K8_eq` | K3Atoms.QuantumPeriodsHigher, K3Atoms.SliceBetaPeriods | `Z6_slice_period`: the printed value `K₆ = −7.0347267521… (1 − i)` follows with `A(γ₋) = e^{−iπ/4} B(1/4, 1/2)` at `a = 1`; that evaluation of the slice period is not part of this statement (see `SliceBetaPeriods.K6_eq`).; `Z8_slice_period`: the printed value `K₈ = −228.0266470518… (1 + i)` follows with `B(γ₋) = −e^{iπ/4} B(3/4, 1/2)` at `a = 1`; that evaluation of the slice period is not part of this statement (see `SliceBetaPeriods.K8_eq`). |
| l. 5286 | 5286 | `K3Atoms.DetTwoRay.arc_sum_one`, `K3Atoms.DetTwoRay.arc_sum_two`, `K3Atoms.DetTwoRay.arc_sum_three` | K3Atoms.DetTwoRay |  |
| `eq:det-singlecycle` | 5339 | `K3Atoms.CentralCharge.slice_central_charge`, `K3Atoms.SliceBetaPeriods.gammaMinus_Z0` | K3Atoms.CentralCharge, K3Atoms.SliceBetaPeriods | `slice_central_charge`: Explicit cycles on one sheet; `γ₊`, `γ₋` spanning `H₁` is not formalised. Total differentials at the base point `(a, 0)`. |
| `eq:det-twoterm` | 5364 | `K3Atoms.DetJumps.DetJumpData.slice_conjAt_iff` | K3Atoms.ConjJumps |  |

### 9.5 The zero divisor on the symmetric slice

| Reference | v3 line | Lean declaration(s) | Module | Caveat |
|---|---|---|---|---|
| l. 5426–5428 | 5426–5428 | `K3Atoms.WronskianConjugation.not_both_zero`, `K3Atoms.WronskianConjugation.conj_pair_ne_zero` | K3Atoms.WronskianConjugation |  |
| `lem:det-reflection` | 5432 | `K3Atoms.DetTSystem.Reflection`, `K3Atoms.DetTSystem.Reflection.eq_zero_iff`, `K3Atoms.HWKB.DetDataCore.ofZeros`, `K3Atoms.HWKB.DetAsympCore.ofZeros`, `K3Atoms.SpecialValues.reflection_at_zero`, `K3Atoms.SpecialValues.D00_on_line`, `K3Atoms.SpecialValues.reflection_logDeriv_at_zero`, `K3Atoms.ZetaReflection.lamRefl`, `K3Atoms.ZetaReflection.ZeroData` | K3Atoms.DetTSystem, K3Atoms.HWKB, K3Atoms.SpecialValues, K3Atoms.ZetaReflection |  |
| l. 5448–5450 | 5448–5450 | `K3Atoms.WronskianConjugation.not_both_zero`, `K3Atoms.WronskianConjugation.conj_pair_ne_zero` | K3Atoms.WronskianConjugation |  |
| `lem:det-tworay` | 5470 | `K3Atoms.DetTwoRay.twoRayProduct`, `K3Atoms.DetTwoRay.prefactor_eq`, `K3Atoms.DetTwoRay.rayIndicator_pi_of_mem_Icc_zero_pi`, `K3Atoms.DetTwoRay.rayIndicator_pi_of_mem_Icc_pi_two_pi`, `K3Atoms.DetTwoRay.rayIndicator_three_pi_div_five_of_mem_Icc_zero`, `K3Atoms.DetTwoRay.rayIndicator_three_pi_div_five_of_mem_Icc`, `K3Atoms.DetTwoRay.arc_sum_one`, `K3Atoms.DetTwoRay.arc_sum_two`, `K3Atoms.DetTwoRay.arc_sum_three`, `K3Atoms.DetTwoRay.rayIndicator_add_eq_threeArc`, `K3Atoms.DetTwoRay.threeArc_zero`, `K3Atoms.DetTwoRay.threeArc_pi`, `K3Atoms.DetTwoRay.indicator_twoRayProduct_of_off_rays`, `K3Atoms.DetTwoRay.indicator_twoRayProduct_zero`, `K3Atoms.DetTwoRay.single_ray`, `K3Atoms.DetTwoRay.det_tworay`, `K3Atoms.DetTwoRay.det_tworay_values`, `K3Atoms.LevinCartan.exists_isC0Set_rayProduct_of_hasDiscDensityLE`, `K3Atoms.LevinCartan.single_ray_near_of_hasDiscDensityLE`, `K3Atoms.DetTwoRay.det_tworay_of_bohrSommerfeld`, `K3Atoms.DetTwoRay.indicator`, `K3Atoms.DetTwoRay.IsC0Set`, `K3Atoms.DetTwoRay.IsCRG`, `K3Atoms.DetTwoRay.RegularDensity`, `K3Atoms.DetTwoRay.rayProduct`, `K3Atoms.DetTwoRay.rayIndicator`, `K3Atoms.LevinIndicator.indicator_rayProduct_self`, `K3Atoms.LevinNear.single_ray_near`, `K3Atoms.LevinProduct.isCRG_mul` | K3Atoms.DetTwoRay, K3Atoms.LevinCartan, K3Atoms.LevinDensity, K3Atoms.LevinGrowth, K3Atoms.LevinIndicator, K3Atoms.LevinNear, K3Atoms.LevinProduct | `indicator_twoRayProduct_of_off_rays`: The formula off the two zero rays, by the off-ray single-ray theorem alone; the full lemma (completely regular growth, all `θ`, including `h(π) = β`) is `det_tworay`. |
| `eq:det-threearc` | 5476 | `K3Atoms.DetTwoRay.arcA`, `K3Atoms.DetTwoRay.arcC`, `K3Atoms.DetTwoRay.threeArc` | K3Atoms.DetTwoRay |  |
| l. 5493–5499 | 5493–5499 | `K3Atoms.LevinCartan.exists_isC0Set_rayProduct_of_hasDiscDensityLE`, `K3Atoms.LevinCartan.single_ray_near_of_hasDiscDensityLE`, `K3Atoms.LevinIndicator.indicator_rayProduct_self`, `K3Atoms.LevinNear.single_ray_near` | K3Atoms.LevinCartan, K3Atoms.LevinIndicator, K3Atoms.LevinNear |  |
| l. 5493–5501 | 5493–5501 | `K3Atoms.DetTwoRay.rayIndicator`, `K3Atoms.LevinProduct.isCRG_mul` | K3Atoms.LevinGrowth, K3Atoms.LevinProduct |  |
| `rem:det-oneray` | 5519 | `K3Atoms.DetTwoRay.oneray`, `K3Atoms.DetTwoRay.oneray_pi_zero`, `K3Atoms.DetTwoRay.oneray_pi_pi`, `K3Atoms.DetTwoRay.oneray_reflected_zero`, `K3Atoms.DetTwoRay.oneray_reflected_pi`, `K3Atoms.DetTwoRay.oneray_comparison`, `K3Atoms.DetTwoRay.indicator_oneray_zero` | K3Atoms.DetTwoRay |  |
| l. 5562–5567 | 5562–5567 | `K3Atoms.CentralCharge.branchPlus`, `K3Atoms.CentralCharge.gammaPlus`, `K3Atoms.CentralCharge.gammaPlus_Z0`, `K3Atoms.CentralCharge.sliceBPS`, `K3Atoms.CentralCharge.slice_central_charge` | K3Atoms.CentralCharge | `slice_central_charge`: Explicit cycles on one sheet; `γ₊`, `γ₋` spanning `H₁` is not formalised. Total differentials at the base point `(a, 0)`. |
| l. 5567–5568 | 5567–5568 | `K3Atoms.CentralCharge.sliceZ_perp` | K3Atoms.CentralCharge |  |

### 9.6 Consequences for the zeta normalisation

| Reference | v3 line | Lean declaration(s) | Module | Caveat |
|---|---|---|---|---|
| `eq:det-D0` | 5658 | `K3Atoms.GammaValues.D0_from_gamma`, `K3Atoms.HWKB.DetDataBase`, `K3Atoms.HWKB.DetData`, `K3Atoms.HWKB.DetAsympBase`, `K3Atoms.HWKB.DetAsymp`, `K3Atoms.SpecialValues.D00`, `K3Atoms.SpecialValues.D00_of_sibuya`, `K3Atoms.SpecialValues.bessel_form`, `K3Atoms.SpecialValues.norm_D00`, `K3Atoms.SpecialValues.arg_D00`, `K3Atoms.SpecialValues.D00_eq_two_goldenRatio_mul` | K3Atoms.GammaValues, K3Atoms.HWKB, K3Atoms.SpecialValues |  |
| l. 5665–5666 | 5665–5666 | `K3Atoms.SpecialValues.im_D00` | K3Atoms.SpecialValues |  |
| l. 5667–5669 | 5667–5669 | `K3Atoms.GammaValues.y00_mul_y01` | K3Atoms.GammaValues |  |
| l. 5670–5672 | 5670–5672 | `K3Atoms.SpecialValues.one_add_omega_mul_wronskian`, `K3Atoms.SpecialValues.D00_of_sibuya` | K3Atoms.SpecialValues |  |
| `eq:det-zeta-refl` | 5687 | `K3Atoms.HWKB.DetData`, `K3Atoms.HWKB.DetDataCore.ofZeros`, `K3Atoms.HWKB.DetDataBase.ofZeroFamily`, `K3Atoms.HWKB.DetAsymp`, `K3Atoms.HWKB.DetAsympCore.ofZeros`, `K3Atoms.HWKB.DetAsympBase.ofZeroFamily`, `K3Atoms.SpecialValues.omegaPow`, `K3Atoms.SpecialValues.zeta_refl_consequences`, `K3Atoms.ZetaReflection.lamRefl`, `K3Atoms.ZetaReflection.lamRefl_cpow_neg`, `K3Atoms.ZetaReflection.ZeroData`, `K3Atoms.ZetaReflection.ZeroData.zeta`, `K3Atoms.ZetaReflection.ZeroData.zeta_refl`, `K3Atoms.ZetaReflection.ZetaContinuation`, `K3Atoms.ZetaReflection.ZetaContinuation.refl_eqOn`, `K3Atoms.ZetaReflection.ZetaContinuation.zeta_refl_nhds_zero`, `K3Atoms.ZetaReflection.ZetaContinuation.zeta_refl_one` | K3Atoms.HWKB, K3Atoms.SpecialValues, K3Atoms.ZetaReflection |  |
| `eq:det-zeta-real` | 5708 | `K3Atoms.HWKB.WKBLead.zeta_deriv_real_wkb`, `K3Atoms.HWKB.HypWKB.zeta_deriv_real_wkb`, `K3Atoms.HWKB.zeta_deriv_real`, `K3Atoms.SpecialValues.zeta_refl_consequences` | K3Atoms.HWKB, K3Atoms.SpecialValues | `zeta_deriv_real`: Given the abstract `Hyp` (near repackaging); the faithful version from `HypWKB` is `HypWKB.zeta_deriv_real_wkb`. |
| l. 5712–5715 | 5712–5715 | `K3Atoms.HWKB.WKBLead.zetanorm_canonical`, `K3Atoms.HWKB.HypWKB.zetanorm_canonical`, `K3Atoms.HWKB.DetAsympBase.ofVoros` | K3Atoms.HWKBConsequences, K3Atoms.HWKBVoros | `ofVoros`: the continuation of `ζ_D` to `voroStrip` and the sector hypothesis are inputs, as for `voros_log_canonical`; the expansion `h` is an input here (derived from `(H_WKB)` in `DetAsymp.ofWKB`). |
| `lem:det-strip` | 5717 | `K3Atoms.StripContour.im_walk_o_p_ne_zero`, `K3Atoms.StripContour.im_walk_o_m_ne_zero`, `K3Atoms.StripContour.im_walk_ne_zero`, `K3Atoms.StripContour.im_upperPath_ne_zero`, `K3Atoms.StripContour.im_lowerPath_ne_zero` | K3Atoms.StripContour | `im_walk_o_p_ne_zero`: "All paths" modelled as edge walks (lifts of paths through the edges `[0, ±i√a]`, either sheet); that every path is homotopic to one, and homotopy invariance, stay on paper.; `im_walk_o_m_ne_zero`: "All paths" modelled as edge walks (lifts of paths through the edges `[0, ±i√a]`, either sheet); that every path is homotopic to one, and homotopy invariance, stay on paper.; `im_walk_ne_zero`: "All paths" modelled as edge walks (lifts of paths through the edges `[0, ±i√a]`, either sheet); that every path is homotopic to one, and homotopy invariance, stay on paper.; `im_upperPath_ne_zero`: Along the model path `i√a → 0 → x₀` (branch continued through the upper half-plane); that a phase-0 trajectory gives the same integral (Cauchy) stays on paper.; `im_lowerPath_ne_zero`: Along the model path `−i√a → 0 → x₀` (conjugate branch, through the lower half-plane); that a phase-0 trajectory gives the same integral (Cauchy) stays on paper. |
| l. 5736–5738 | 5736–5738 | `K3Atoms.StripContour.Ap_eq_exp`, `K3Atoms.StripContour.Am_eq_exp`, `K3Atoms.StripContour.walk_o_p`, `K3Atoms.StripContour.walk_o_m`, `K3Atoms.StripContour.edge_branch` | K3Atoms.StripContour | `walk_o_p`: "All paths" modelled as edge walks (lifts of paths through the edges `[0, ±i√a]`, either sheet); that every path is homotopic to one, and homotopy invariance, stay on paper.; `walk_o_m`: "All paths" modelled as edge walks (lifts of paths through the edges `[0, ±i√a]`, either sheet); that every path is homotopic to one, and homotopy invariance, stay on paper. |
| l. 5736–5740 | 5736–5740 | `K3Atoms.StripLemma.im_period_ne_zero` | K3Atoms.StripLemma |  |
| l. 5738–5740 | 5738–5740 | `K3Atoms.StripContour.im_walk_o_p`, `K3Atoms.StripContour.im_walk_o_m`, `K3Atoms.StripContour.im_walk_o_p_ne_zero`, `K3Atoms.StripContour.im_walk_o_m_ne_zero`, `K3Atoms.StripContour.im_walk_ne_zero` | K3Atoms.StripContour | `im_walk_o_p`: "All paths" modelled as edge walks (lifts of paths through the edges `[0, ±i√a]`, either sheet); that every path is homotopic to one, and homotopy invariance, stay on paper.; `im_walk_o_m`: "All paths" modelled as edge walks (lifts of paths through the edges `[0, ±i√a]`, either sheet); that every path is homotopic to one, and homotopy invariance, stay on paper.; `im_walk_o_p_ne_zero`: "All paths" modelled as edge walks (lifts of paths through the edges `[0, ±i√a]`, either sheet); that every path is homotopic to one, and homotopy invariance, stay on paper.; `im_walk_o_m_ne_zero`: "All paths" modelled as edge walks (lifts of paths through the edges `[0, ±i√a]`, either sheet); that every path is homotopic to one, and homotopy invariance, stay on paper.; `im_walk_ne_zero`: "All paths" modelled as edge walks (lifts of paths through the edges `[0, ±i√a]`, either sheet); that every path is homotopic to one, and homotopy invariance, stay on paper. |
| l. 5743–5744 | 5743–5744 | `K3Atoms.StripContour.continuousOn_sqrtQ_closedQuadrant` | K3Atoms.StripContour |  |
| l. 5743–5747 | 5743–5747 | `K3Atoms.StripContour.im_upperPath` | K3Atoms.StripContour | `im_upperPath`: Along the model path `i√a → 0 → x₀` (branch continued through the upper half-plane); that a phase-0 trajectory gives the same integral (Cauchy) stays on paper. |
| l. 5743–5748 | 5743–5748 | `K3Atoms.StripContour.im_upperPath_ne_zero`, `K3Atoms.StripLemma.strip_im_ne_zero` | K3Atoms.StripContour, K3Atoms.StripLemma | `im_upperPath_ne_zero`: Along the model path `i√a → 0 → x₀` (branch continued through the upper half-plane); that a phase-0 trajectory gives the same integral (Cauchy) stays on paper. |
| l. 5747–5748 | 5747–5748 | `K3Atoms.StripContour.im_lowerPath_ne_zero` | K3Atoms.StripContour | `im_lowerPath_ne_zero`: Along the model path `−i√a → 0 → x₀` (conjugate branch, through the lower half-plane); that a phase-0 trajectory gives the same integral (Cauchy) stays on paper. |
| `prop:det-log2` | 5791 | `K3Atoms.HWKB.WKBLead.det_log2_wkb`, `K3Atoms.HWKB.HypWKB.det_log2_wkb`, `K3Atoms.HWKB.det_log2_golden_of_wkb`, `K3Atoms.DetLG.det_log2_golden_of_lg`, `K3Atoms.DetLG.det_log2_golden_of_liouville`, `K3Atoms.DetLG.det_log2_golden_of_recessive'`, `K3Atoms.DetLG.det_log2_golden_of_lg_no_sec`, `K3Atoms.DetLG.det_log2_golden_of_liouvilleData`, `K3Atoms.DetLG.det_log2_golden_of_recessive`, `K3Atoms.HWKB.Hyp`, `K3Atoms.HWKB.HypBase`, `K3Atoms.HWKB.det_log2_core`, `K3Atoms.HWKB.det_log2`, `K3Atoms.HWKB.det_log2_golden_of_zeros_lead`, `K3Atoms.HWKB.det_log2_golden_of_zeros`, `K3Atoms.HWKB.det_log2_golden_of_lead` | K3Atoms.HWKB, K3Atoms.HWKBVorosNoCont, K3Atoms.DetLG, K3Atoms.DetLGMain, K3Atoms.DetLGSector, K3Atoms.DetLGStrip, K3Atoms.DetLGUnique, K3Atoms.HWKBVoros | `det_log2_golden_of_wkb`: the sector hypothesis on the zeros is added; of `(H_WKB)` (as in `HypWKB`) only the decomposition `D = e^{F + w}`, `\|e^w\| = 2` and the first-order remainder of the expansion are used.; `det_log2_golden_of_lg`: `(H_WKB)` is replaced by `VolterraLG` and `LiouvilleNormalForm`, as in v3; the sector hypothesis on the zeros is added, as in `det_log2_golden_of_lead`.; `det_log2_golden_of_liouville`: the first upload of v3 assumed (H_WKB); here its leading-order content is derived from the Liouville normal form of `D`, the geometric input of the v3 proof of Theorem `thm:det-lg`.; `det_log2_golden_of_recessive'`: as `det_log2_golden_of_liouville`, with the weaker input `RecessiveNormalForm D`.; `det_log2_golden_of_lg_no_sec`: `(H_WKB)` is replaced by `VolterraLG` and `LiouvilleNormalForm`, as in v3; no sector hypothesis on the zeros beyond the branch condition `arg λ < 3π/5` of the zero data.; `det_log2_golden_of_liouvilleData`: the first upload of v3 assumed (H_WKB); here its leading-order content is derived from `LiouvilleData D`, the geometric input of the v3 proof of Theorem `thm:det-lg`.; `det_log2_golden_of_recessive`: `(H_WKB)` is replaced by `VolterraLG` and `RecessiveNormalForm`, as in v3; no sector hypothesis on the zeros beyond the branch condition `arg λ < 3π/5` of the zero data.; `det_log2`: Given the abstract `Hyp` (near repackaging); the faithful version from `HypWKB` is `HypWKB.det_log2_wkb`.; `det_log2_golden_of_zeros_lead`: the continuation of `ζ_D` (with `0`, `1` regular) and the sector hypothesis are inputs; `(H_WKB)` only at leading order on the positive axis (`WKBLead`), a theorem of classical asymptotics in the paper's setting, taken as a hypothesis.; `det_log2_golden_of_zeros`: the continuation of `ζ_D` (with `0`, `1` regular) and the sector hypothesis are inputs; `(H_WKB)` as in `HypWKB`.; `det_log2_golden_of_lead`: the sector hypothesis on the zeros is added; `(H_WKB)` only at leading order on the positive axis (`WKBLead`), taken as a hypothesis (v3 proves it, Theorem `thm:det-lg`). |
| l. 5804–5809 | 5804–5809 | `K3Atoms.HWKB.WKBLead.toHypBase`, `K3Atoms.HWKB.WKBLead.toHyp`, `K3Atoms.HWKB.HypWKB.toHyp` | K3Atoms.HWKB |  |
| `cor:det-golden` | 5824 | `K3Atoms.HWKB.WKBLead.det_golden_re_wkb`, `K3Atoms.HWKB.WKBLead.det_golden_wkb`, `K3Atoms.HWKB.HypWKB.det_golden_re_wkb`, `K3Atoms.HWKB.HypWKB.det_golden_wkb`, `K3Atoms.HWKB.det_log2_golden_of_wkb`, `K3Atoms.DetLG.det_golden_re_lg`, `K3Atoms.DetLG.det_log2_golden_of_lg`, `K3Atoms.DetLG.det_log2_golden_of_liouville`, `K3Atoms.DetLG.det_log2_golden_of_recessive'`, `K3Atoms.DetLG.det_log2_golden_of_lg_no_sec`, `K3Atoms.DetLG.det_log2_golden_of_liouvilleData`, `K3Atoms.DetLG.det_log2_golden_of_recessive`, `K3Atoms.HWKB.det_golden_re`, `K3Atoms.HWKB.det_golden_of_im`, `K3Atoms.HWKB.det_golden`, `K3Atoms.HWKB.det_log2_golden_of_zeros_lead`, `K3Atoms.HWKB.det_log2_golden_of_zeros`, `K3Atoms.HWKB.det_log2_golden_of_lead`, `K3Atoms.SpecialValues.norm_D00_div_two`, `K3Atoms.SpecialValues.golden_algebra`, `K3Atoms.SpecialValues.golden_algebra_re`, `K3Atoms.SpecialValues.golden_algebra_of_im` | K3Atoms.HWKB, K3Atoms.HWKBVorosNoCont, K3Atoms.DetLG, K3Atoms.DetLGMain, K3Atoms.DetLGSector, K3Atoms.DetLGStrip, K3Atoms.DetLGUnique, K3Atoms.HWKBVoros, K3Atoms.SpecialValues | `det_golden_re_wkb`: v3 splits Cor. `cor:det-golden` into (i) this unconditional part and (ii) the part needing the zero sectors (`WKBLead.det_golden_wkb`).; `det_golden_wkb`: v3 splits Cor. `cor:det-golden`; this is part (ii), which uses the reflection of `ζ_D` (the zero sectors) through `Im ζ_D′(0) = 0`; part (i) is `WKBLead.det_golden_re_wkb`.; `det_golden_re_wkb`: v3 splits Cor. `cor:det-golden` into (i) this unconditional part and (ii) the part needing the zero sectors (`HypWKB.det_golden_wkb`).; `det_golden_wkb`: v3 splits Cor. `cor:det-golden`; this is part (ii) (uses the reflection, i.e. the zero sectors); part (i) is `HypWKB.det_golden_re_wkb`.; `det_log2_golden_of_wkb`: the sector hypothesis on the zeros is added; of `(H_WKB)` (as in `HypWKB`) only the decomposition `D = e^{F + w}`, `\|e^w\| = 2` and the first-order remainder of the expansion are used.; `det_golden_re_lg`: `WKBLead` ((H_WKB) of the first v3 upload, at leading order) is replaced by `VolterraLG` and `LiouvilleNormalForm`, as in v3.; `det_log2_golden_of_lg`: `(H_WKB)` is replaced by `VolterraLG` and `LiouvilleNormalForm`, as in v3; the sector hypothesis on the zeros is added, as in `det_log2_golden_of_lead`.; `det_log2_golden_of_liouville`: the first upload of v3 assumed (H_WKB); here its leading-order content is derived from the Liouville normal form of `D`, the geometric input of the v3 proof of Theorem `thm:det-lg`.; `det_log2_golden_of_recessive'`: as `det_log2_golden_of_liouville`, with the weaker input `RecessiveNormalForm D`.; `det_log2_golden_of_lg_no_sec`: `(H_WKB)` is replaced by `VolterraLG` and `LiouvilleNormalForm`, as in v3; no sector hypothesis on the zeros beyond the branch condition `arg λ < 3π/5` of the zero data.; `det_log2_golden_of_liouvilleData`: the first upload of v3 assumed (H_WKB); here its leading-order content is derived from `LiouvilleData D`, the geometric input of the v3 proof of Theorem `thm:det-lg`.; `det_log2_golden_of_recessive`: `(H_WKB)` is replaced by `VolterraLG` and `RecessiveNormalForm`, as in v3; no sector hypothesis on the zeros beyond the branch condition `arg λ < 3π/5` of the zero data.; `det_golden_re`: v3 splits Cor. `cor:det-golden` into (i) this unconditional part and (ii) the part needing the zero sectors (`det_golden_of_im`, `det_golden`).; `det_golden_of_im`: v3 splits Cor. `cor:det-golden`; this is part (ii) with the input `Im ζ_D′(0) = 0` (from the zero sectors) made explicit.; `det_golden`: Given the abstract `Hyp` (near repackaging); the faithful version from `HypWKB` is `HypWKB.det_golden_wkb`. v3 splits Cor. `cor:det-golden` into (i) an unconditional part (`det_golden_re`) and (ii) the part needing the zero sectors; this is (ii), derived as (i) plus `Im ζ_D′(0) = 0` from the reflection (`zeta_deriv_real`, `det_golden_of_im`).; `det_log2_golden_of_zeros_lead`: the continuation of `ζ_D` (with `0`, `1` regular) and the sector hypothesis are inputs; `(H_WKB)` only at leading order on the positive axis (`WKBLead`), a theorem of classical asymptotics in the paper's setting, taken as a hypothesis.; `det_log2_golden_of_zeros`: the continuation of `ζ_D` (with `0`, `1` regular) and the sector hypothesis are inputs; `(H_WKB)` as in `HypWKB`.; `det_log2_golden_of_lead`: the sector hypothesis on the zeros is added; `(H_WKB)` only at leading order on the positive axis (`WKBLead`), taken as a hypothesis (v3 proves it, Theorem `thm:det-lg`).; `golden_algebra_re`: v3 splits Cor. `cor:det-golden` into an unconditional part (this algebra) and a part needing the zero sectors (`golden_algebra_of_im`).; `golden_algebra_of_im`: v3 splits Cor. `cor:det-golden`; this is the step from the unconditional part (`golden_algebra_re`) to the full statement, given `Im z = 0` (from the zero sectors). |
| `eq:det-golden` | 5832 | `K3Atoms.HWKB.det_golden_of_im`, `K3Atoms.HWKB.det_golden`, `K3Atoms.SpecialValues.golden_algebra`, `K3Atoms.SpecialValues.golden_algebra_of_im` | K3Atoms.HWKB, K3Atoms.SpecialValues | `det_golden_of_im`: v3 splits Cor. `cor:det-golden`; this is part (ii) with the input `Im ζ_D′(0) = 0` (from the zero sectors) made explicit.; `det_golden`: Given the abstract `Hyp` (near repackaging); the faithful version from `HypWKB` is `HypWKB.det_golden_wkb`. v3 splits Cor. `cor:det-golden` into (i) an unconditional part (`det_golden_re`) and (ii) the part needing the zero sectors; this is (ii), derived as (i) plus `Im ζ_D′(0) = 0` from the reflection (`zeta_deriv_real`, `det_golden_of_im`).; `golden_algebra_of_im`: v3 splits Cor. `cor:det-golden`; this is the step from the unconditional part (`golden_algebra_re`) to the full statement, given `Im z = 0` (from the zero sectors). |
| l. 5859–5862 | 5859–5862 | `K3Atoms.SpecialValues.norm_D00_div_two` | K3Atoms.SpecialValues |  |
| l. 5933–5939 | 5933–5939 | `K3Atoms.SpecialValues.sum_omega_pow` | K3Atoms.SpecialValues |  |
| l. 5933–5941 | 5933–5941 | `K3Atoms.HWKB.assembly_hadamard` | K3Atoms.HWKBConsequences |  |
| l. 5934–5943 | 5934–5943 | `K3Atoms.HWKB.WKBLead.assembly_wkb`, `K3Atoms.HWKB.HypWKB.assembly_wkb` | K3Atoms.HWKBConsequences |  |
| l. 5939–5942 | 5939–5942 | `K3Atoms.HWKB.assembly_const_of_wkb`, `K3Atoms.HWKB.WKBLead.assembly_const`, `K3Atoms.HWKB.HypWKB.assembly_const`, `K3Atoms.HWKB.assembly_const_of_zeros_lead`, `K3Atoms.HWKB.assembly_const_of_zeros`, `K3Atoms.HWKB.assembly_const_of_lead` | K3Atoms.HWKBVorosNoCont, K3Atoms.HWKBConsequences, K3Atoms.HWKBVoros |  |

### 9.7 The Painlev\'e~I dictionary along a trajectory

| Reference | v3 line | Lean declaration(s) | Module | Caveat |
|---|---|---|---|---|
| l. 5950–5954 | 5950–5954 | `K3Atoms.PainleveLaurent.q`, `K3Atoms.PainleveLaurent.laurent_coeffs_iff`, `K3Atoms.PainleveLaurent.laurent_residual` | K3Atoms.PainleveLaurent |  |
| l. 5974–5975 | 5974–5975 | `K3Atoms.SpecialValues.adjacent_wronskian_one`, `K3Atoms.SpecialValues.norm_adjacent_wronskian` | K3Atoms.SpecialValues |  |

## 10 Outlook

| Reference | v3 line | Lean declaration(s) | Module | Caveat |
|---|---|---|---|---|
| `conj:jumps` | 6302 | `K3Atoms.DetJumps.DetJumpData`, `K3Atoms.DetJumps.DetJumpData.jumpRHS`, `K3Atoms.DetJumps.DetJumpData.ConjJumpsAt`, `K3Atoms.DetJumps.ConjJumps`, `K3Atoms.DetJumps.conj_exp` | K3Atoms.ConjJumps | `ConjJumps`: Generic points of the active ray only (`GenericAt`: `γ` the only active class); the wall form (sum over active classes) is not formalised. Principal `log`, meant where `\|e^{−𝒱_γ}\| < 1`. |
| l. 6304–6307 | 6304–6307 | `K3Atoms.DetJumps.DetJumpData.Active` | K3Atoms.ConjJumps |  |
| l. 6321–6324 | 6321–6324 | `K3Atoms.DetJumps.DetJumpData.voros` | K3Atoms.ConjJumps |  |
| l. 6327–6330 | 6327–6330 | `K3Atoms.DetJumps.conj_jump_eq_U` | K3Atoms.ConjJumps |  |
| l. 6330–6337 | 6330–6337 | `K3Atoms.DetJumps.DetJumpData.slice_conjAt_iff` | K3Atoms.ConjJumps |  |
| l. 6331–6335 | 6331–6335 | `K3Atoms.CentralCharge.slice_legendre`, `K3Atoms.CentralCharge.slice_central_charge` | K3Atoms.CentralCharge | `slice_central_charge`: Explicit cycles on one sheet; `γ₊`, `γ₋` spanning `H₁` is not formalised. Total differentials at the base point `(a, 0)`. |
| l. 6344–6346 | 6344–6346 | `K3Atoms.DetJumps.pentagon_factors` | K3Atoms.ConjJumps |  |

## A The resonant product in detail

### A.1 Critical points and Hessians

| Reference | v3 line | Lean declaration(s) | Module | Caveat |
|---|---|---|---|---|
| l. 6437–6443 | 6437–6443 | `K3Atoms.MirrorModels.P1_logHessian`, `K3Atoms.MirrorModels.deriv_deriv_Wu` | K3Atoms.MirrorModels | `P1_logHessian`: Coefficient bookkeeping (a ring identity); the genuine log-Hessian is `deriv_deriv_Wu`. |
| `eq:app-hess` | 6445 | `K3Atoms.MirrorModels.P1_logHessian`, `K3Atoms.MirrorModels.P1xP1_critical`, `K3Atoms.MirrorModels.deriv_deriv_Wu`, `K3Atoms.MirrorModels.logHess`, `K3Atoms.MirrorModels.P1xP1_crit_data` | K3Atoms.MirrorModels | `P1_logHessian`: Coefficient bookkeeping (a ring identity); the genuine log-Hessian is `deriv_deriv_Wu`.; `P1xP1_critical`: Algebra only; the computed critical point, log-Hessian and determinant are `P1xP1_crit_data`. |

### A.4 The K\"unneth tables

| Reference | v3 line | Lean declaration(s) | Module | Caveat |
|---|---|---|---|---|
| `app:kunneth` | 6513 | `K3Atoms.KunnethTables.rhom` | K3Atoms.KunnethTables |  |
| l. 6515–6518 | 6515–6518 | `K3Atoms.KunnethTables.rhom` | K3Atoms.KunnethTables |  |
| l. 6527–6528 | 6527–6528 | `K3Atoms.KunnethTables.table_O_O10`, `K3Atoms.KunnethTables.table_O_O01` | K3Atoms.KunnethTables |  |
| l. 6529–6531 | 6529–6531 | `K3Atoms.KunnethTables.table_O10_O11`, `K3Atoms.KunnethTables.table_O01_O11` | K3Atoms.KunnethTables |  |
| l. 6532–6533 | 6532–6533 | `K3Atoms.KunnethTables.table_O_O11` | K3Atoms.KunnethTables |  |
| l. 6534–6535 | 6534–6535 | `K3Atoms.KunnethTables.table_O10_O01`, `K3Atoms.KunnethTables.table_O01_O10` | K3Atoms.KunnethTables |  |
| l. 6536–6537 | 6536–6537 | `K3Atoms.KunnethTables.table_O10_O`, `K3Atoms.KunnethTables.table_O01_O` | K3Atoms.KunnethTables |  |
| l. 6538–6540 | 6538–6540 | `K3Atoms.KunnethTables.table_O11_O10`, `K3Atoms.KunnethTables.table_O11_O01` | K3Atoms.KunnethTables |  |
| l. 6541 | 6541 | `K3Atoms.KunnethTables.table_O11_O` | K3Atoms.KunnethTables |  |
| l. 6545–6546 | 6545–6546 | `K3Atoms.KunnethTables.rhom_O_neg_one_left`, `K3Atoms.KunnethTables.rhom_O_neg_one_right`, `K3Atoms.KunnethTables.backward_has_neg_one` | K3Atoms.KunnethTables |  |
| l. 6547–6549 | 6547–6549 | `K3Atoms.KunnethTables.orthogonal_middle` | K3Atoms.KunnethTables |  |

### A.5 Gluing inequalities and the entry time

| Reference | v3 line | Lean declaration(s) | Module | Caveat |
|---|---|---|---|---|
| l. 6577–6595 | 6577–6595 | `K3Atoms.ExtExceptional.prodGlued_iff` | K3Atoms.ExtExceptional |  |
| l. 6580–6583 | 6580–6583 | `K3Atoms.ExtExceptional.prodGlued_iff_shifts` | K3Atoms.ExtExceptional |  |
| l. 6590–6592 | 6590–6592 | `K3Atoms.ExtExceptional.mixed_iff` | K3Atoms.ExtExceptional |  |
| l. 6594–6595 | 6594–6595 | `K3Atoms.ExtExceptional.prodGlued_diag_iff` | K3Atoms.ExtExceptional |  |

### A.7 The deformation: exact splitting, two clocks, wall splitting

| Reference | v3 line | Lean declaration(s) | Module | Caveat |
|---|---|---|---|---|
| l. 6645–6650 | 6645–6650 | `K3Atoms.SplittingTaylor.taylor3`, `K3Atoms.SplittingTaylor.splitting_isBigO` | K3Atoms.SplittingTaylor |  |
| l. 6651–6653 | 6651–6653 | `K3Atoms.SplittingTaylor.splitting_taylor_poly`, `K3Atoms.SplittingTaylor.splitting_bound` | K3Atoms.SplittingTaylor |  |
| l. 6654–6664 | 6654–6664 | `K3Atoms.MirrorModels.clock_parts` | K3Atoms.MirrorModels |  |
| l. 6689–6693 | 6689–6693 | `K3Atoms.EntryTime.detuned_two_walls` | K3Atoms.EntryTime |  |
| l. 6695–6696 | 6695–6696 | `K3Atoms.WallSplitting.separation_isBigO` | K3Atoms.WallSplitting |  |
| l. 6695–6698 | 6695–6698 | `K3Atoms.WallSplitting.separation_isBigO_sq` | K3Atoms.WallSplitting | `separation_isBigO_sq`: `τ₀(π − ψ) = τ₀(ψ)` is assumed for all real `ψ` (harmless: a symmetric extension exists and the conclusion is local at `π/2`); smoothness of `τ₀` is an input, as in the paper. |
| l. 6697–6698 | 6697–6698 | `K3Atoms.WallSplitting.deriv_zero_of_symm` | K3Atoms.WallSplitting | `deriv_zero_of_symm`: `τ₀(π − ψ) = τ₀(ψ)` is assumed for all real `ψ` (harmless: a symmetric extension exists and the conclusion is local at `π/2`); smoothness of `τ₀` is an input, as in the paper. |
| l. 6701–6706 | 6701–6706 | `K3Atoms.PhaseAlignment.flicker_times`, `K3Atoms.PhaseAlignment.flicker_spacing`, `K3Atoms.PhaseAlignment.flicker_spacing_tendsto` | K3Atoms.PhaseAlignment | `flicker_times`: Exactly affine gap; a gap of bounded rate is `flicker_spacing`, the asymptotic spacing for `g′ → s` is `flicker_spacing_tendsto`.; `flicker_spacing`: `g` is an abstract differentiable gap; the bounds on `g′` are hypotheses.; `flicker_spacing_tendsto`: `g` is an abstract differentiable gap and the rate `g′ → s` is the hypothesis (the paper's "when `g_B` grows at the rate `s_f`"); that the paper's `g_B` has this rate is not formalised. |

## B The determinant--period check at leading order

| Reference | v3 line | Lean declaration(s) | Module | Caveat |
|---|---|---|---|---|
| `app:det` | 6709 | `K3Atoms.DetTwoRay.RegularDensity.of_bohrSommerfeld`, `K3Atoms.DetTwoRay.regularDensity_quantized`, `K3Atoms.DetTwoRay.det_tworay_of_bohrSommerfeld` | K3Atoms.LevinDensity |  |
| l. 6734–6737 | 6734–6737 | `K3Atoms.StripContour.β` | K3Atoms.StripContour |  |

### Route $\alpha$: zero density to growth

| Reference | v3 line | Lean declaration(s) | Module | Caveat |
|---|---|---|---|---|
| l. 6740–6744 | 6740–6744 | `K3Atoms.DetTwoRay.RegularDensity.of_bohrSommerfeld`, `K3Atoms.DetTwoRay.regularDensity_quantized`, `K3Atoms.DetTwoRay.det_tworay_of_bohrSommerfeld` | K3Atoms.LevinDensity |  |
| l. 6756–6759 | 6756–6759 | `K3Atoms.BetaMellin.integral_mellin_one_add`, `K3Atoms.BetaMellin.integral_mellin_one_add_sub` | K3Atoms.Mathlib.BetaMellin | `integral_mellin_one_add_sub`: The Mellin constant in eq:app-lindelof only; the Lindelöf asymptotic itself is not formalised. |
| `eq:app-lindelof` | 6761 | `K3Atoms.BetaMellin.integral_mellin_one_add_sub`, `K3Atoms.BetaMellin.integral_mellin_five_quarters` | K3Atoms.Mathlib.BetaMellin | `integral_mellin_one_add_sub`: The Mellin constant in eq:app-lindelof only; the Lindelöf asymptotic itself is not formalised.; `integral_mellin_five_quarters`: The Mellin constant in eq:app-lindelof only; the Lindelöf asymptotic itself is not formalised. |

### Route $\beta$: analytic continuation of the periods

| Reference | v3 line | Lean declaration(s) | Module | Caveat |
|---|---|---|---|---|
| l. 6774–6782 | 6774–6782 | `K3Atoms.CentralCharge.branchPlus`, `K3Atoms.CentralCharge.gammaPlus`, `K3Atoms.CentralCharge.gammaPlus_Z0`, `K3Atoms.SliceBetaPeriods.branchMinus`, `K3Atoms.SliceBetaPeriods.gammaMinus`, `K3Atoms.SliceBetaPeriods.integral_beta_sqrt`, `K3Atoms.SliceBetaPeriods.gammaMinus_Z0` | K3Atoms.CentralCharge, K3Atoms.SliceBetaPeriods |  |
| l. 6782–6783 | 6782–6783 | `K3Atoms.StripContour.Zp_eq_exp`, `K3Atoms.StripContour.Zm_eq_exp` | K3Atoms.StripContour |  |

### The agreement

| Reference | v3 line | Lean declaration(s) | Module | Caveat |
|---|---|---|---|---|
| l. 6816–6818 | 6816–6818 | `K3Atoms.PeriodLink.hasDerivAt_Z0_b` | K3Atoms.PeriodLink | `hasDerivAt_Z0_b`: Partial derivative at the base point (the total differential is `hasFDerivAt_Z0`). `a, b` label the base point; no hypothesis `Q = x³ + ax + b`. |

### The symplectic constant

| Reference | v3 line | Lean declaration(s) | Module | Caveat |
|---|---|---|---|---|
| l. 6844–6848 | 6844–6848 | `K3Atoms.CentralCharge.periodVec`, `K3Atoms.CentralCharge.centralChargeFam`, `K3Atoms.LegendreComplex.app_symp_cubic` | K3Atoms.CentralCharge, K3Atoms.LegendreComplex | `app_symp_cubic`: Explicit cycles (circles around two pairs of roots, a labelling with `λ ∈ domain`); that they form a symplectic basis of `H₁(E_{a,b})` is not formalised. Total differentials at the base point. Relabelling and transport along paths: `LegendreMonodromy.relabel_SL2`, `LegendreMonodromy.transport_cubic`. |
| l. 6846–6848 | 6846–6848 | `K3Atoms.CentralCharge.hasFDerivAt_centralChargeFam`, `K3Atoms.CentralCharge.wedge_centralChargeFam`, `K3Atoms.LegendreComplex.app_symp_complex`, `K3Atoms.LegendrePeriods.app_symp_total`, `K3Atoms.PeriodLink.hasDerivAt_Z0_a`, `K3Atoms.PeriodLink.hasFDerivAt_Z0` | K3Atoms.CentralCharge, K3Atoms.LegendreComplex, K3Atoms.LegendrePeriods, K3Atoms.PeriodLink | `hasFDerivAt_centralChargeFam`: At the base point (as `PeriodLink.hasFDerivAt_Z0`); `a, b` label the base point.; `wedge_centralChargeFam`: Total differentials at the base point; for the explicit cycles assigned to `γ₁`, `γ₂`.; `app_symp_complex`: Explicit cycles, roots labelled with `λ ∈ domain` (see `legendre_periods_complex`); at the base point; `a, b` label the base point (for the paper's family take `Q = x³ + ax + b`, as in `app_symp_cubic`).; `app_symp_total`: Real three-root locus (`Δ < 0`), explicit cycles, at the base point; `a, b` are base-point labels (translation invariant, no hypothesis `Q = x³ + ax + b`). Complex `(a, b)` with `Δ ≠ 0`: `LegendreComplex.app_symp_complex`, `app_symp_cubic`.; `hasDerivAt_Z0_a`: Partial derivative at the base point (the total differential is `hasFDerivAt_Z0`). `a, b` label the base point; no hypothesis `Q = x³ + ax + b`.; `hasFDerivAt_Z0`: At the base point `(a, b)` (the only point where `Z0`, built from a principal root, is claimed to be the period); `a, b` label the base point, no hypothesis `Q = x³ + ax + b`. |
| `eq:app-symp` | 6849 | `K3Atoms.CentralCharge.legendreForm_periodVec`, `K3Atoms.CentralCharge.wedge_centralChargeFam`, `K3Atoms.CentralCharge.pair_eq_of_legendre`, `K3Atoms.CentralCharge.wedge_eq_pair`, `K3Atoms.CentralCharge.central_charge_cubic`, `K3Atoms.CentralCharge.slice_legendre`, `K3Atoms.CentralCharge.slice_central_charge`, `K3Atoms.GammaValues.beta_quarter_mul_beta_three_quarter`, `K3Atoms.LegendreComplex.legendre_periods_complex`, `K3Atoms.LegendreComplex.app_symp_complex`, `K3Atoms.LegendreComplex.app_symp_cubic`, `K3Atoms.LegendrePeriods.legendre_periods`, `K3Atoms.LegendrePeriods.app_symp`, `K3Atoms.LegendrePeriods.app_symp_total` | K3Atoms.CentralCharge, K3Atoms.GammaValues, K3Atoms.LegendreComplex, K3Atoms.LegendrePeriods | `wedge_centralChargeFam`: Total differentials at the base point; for the explicit cycles assigned to `γ₁`, `γ₂`.; `wedge_eq_pair`: Total differentials at the base point; for the explicit cycles assigned to `γ₁`, `γ₂`.; `central_charge_cubic`: Explicit cycles (circles around two pairs of roots); that they form a basis of `H₁(E_{a,b})` is not formalised. The order `γ₁ ↦ γ_B` gives the `+` sign of eq. `eq:app-symp`; `γ₁ ↦ γ_A` gives `−`. Total differentials at the base point.; `slice_central_charge`: Explicit cycles on one sheet; `γ₊`, `γ₋` spanning `H₁` is not formalised. Total differentials at the base point `(a, 0)`.; `legendre_periods_complex`: Explicit cycles (circles around `[e₁, e₂]` and `[e₂, e₃]`, branches normalised by one square root `σ` of `e₂ − e₁`), roots labelled so that `λ ∈ domain` (always possible: `exists_labelling`; another admissible labelling changes the period vectors by `SL₂(ℤ)`, `LegendreMonodromy.relabel_SL2`). Flipping the sign of one branch flips the sign, as in the paper's `±`; that the two circles form a symplectic basis of `H₁` is not formalised.; `app_symp_complex`: Explicit cycles, roots labelled with `λ ∈ domain` (see `legendre_periods_complex`); at the base point; `a, b` label the base point (for the paper's family take `Q = x³ + ax + b`, as in `app_symp_cubic`).; `app_symp_cubic`: Explicit cycles (circles around two pairs of roots, a labelling with `λ ∈ domain`); that they form a symplectic basis of `H₁(E_{a,b})` is not formalised. Total differentials at the base point. Relabelling and transport along paths: `LegendreMonodromy.relabel_SL2`, `LegendreMonodromy.transport_cubic`.; `legendre_periods`: Real three-root locus, explicit cycles (complex roots: `LegendreComplex.legendre_periods_complex`).; `app_symp`: Partial-derivative form (the total-differential form is `app_symp_total`); real three-root locus (complex roots: `LegendreComplex.app_symp_complex`); `a, b` are base-point labels (translation invariant, no hypothesis `Q = x³ + ax + b`).; `app_symp_total`: Real three-root locus (`Δ < 0`), explicit cycles, at the base point; `a, b` are base-point labels (translation invariant, no hypothesis `Q = x³ + ax + b`). Complex `(a, b)` with `Δ ≠ 0`: `LegendreComplex.app_symp_complex`, `app_symp_cubic`. |
| l. 6853–6858 | 6853–6858 | `K3Atoms.CentralCharge.pair_eq_of_legendre`, `K3Atoms.CentralCharge.wedge_eq_pair`, `K3Atoms.CentralCharge.central_charge_cubic` | K3Atoms.CentralCharge | `wedge_eq_pair`: Total differentials at the base point; for the explicit cycles assigned to `γ₁`, `γ₂`.; `central_charge_cubic`: Explicit cycles (circles around two pairs of roots); that they form a basis of `H₁(E_{a,b})` is not formalised. The order `γ₁ ↦ γ_B` gives the `+` sign of eq. `eq:app-symp`; `γ₁ ↦ γ_A` gives `−`. Total differentials at the base point. |
| l. 6873–6875 | 6873–6875 | `K3Atoms.LegendreComplex.legendre_periods_complex`, `K3Atoms.LegendrePeriods.legendre_periods` | K3Atoms.LegendreComplex, K3Atoms.LegendrePeriods | `legendre_periods_complex`: Explicit cycles (circles around `[e₁, e₂]` and `[e₂, e₃]`, branches normalised by one square root `σ` of `e₂ − e₁`), roots labelled so that `λ ∈ domain` (always possible: `exists_labelling`; another admissible labelling changes the period vectors by `SL₂(ℤ)`, `LegendreMonodromy.relabel_SL2`). Flipping the sign of one branch flips the sign, as in the paper's `±`; that the two circles form a symplectic basis of `H₁` is not formalised.; `legendre_periods`: Real three-root locus, explicit cycles (complex roots: `LegendreComplex.legendre_periods_complex`). |
| l. 6875–6879 | 6875–6879 | `K3Atoms.LemniscaticPeriods.lemniscatic_periods` | K3Atoms.LemniscaticPeriods |  |
| l. 6876–6879 | 6876–6879 | `K3Atoms.LemniscaticPeriods.integral_beta_one`, `K3Atoms.LemniscaticPeriods.integral_beta_x`, `K3Atoms.LemniscaticPeriods.real_periods_lemniscatic` | K3Atoms.LemniscaticPeriods |  |
| l. 6879–6883 | 6879–6883 | `K3Atoms.LemniscaticPeriods.lemniscatic_cross_terms` | K3Atoms.LemniscaticPeriods |  |
| l. 6882–6885 | 6882–6885 | `K3Atoms.GammaValues.beta_quarter_mul_beta_three_quarter` | K3Atoms.GammaValues |  |
| l. 6883–6884 | 6883–6884 | `K3Atoms.LemniscaticPeriods.beta_identity_consistent` | K3Atoms.LemniscaticPeriods |  |
| l. 6883–6886 | 6883–6886 | `K3Atoms.LemniscaticPeriods.beta_identity_of_legendre` | K3Atoms.LemniscaticPeriods |  |

## C Liouville--Green asymptotics of the lateral determinant

| Reference | v3 line | Lean declaration(s) | Module | Caveat |
|---|---|---|---|---|
| `thm:det-lg` | 6978 | `K3Atoms.DetLGOrder.lgOrder_of_dunster`, `K3Atoms.DetLGOrder.det_lg_allorders` | K3Atoms.DetLGOrder | `lgOrder_of_dunster`: Dunster's theorem and Lemma `lem:det-lg-coeff`(b), (c) are hypotheses (`DunsterLG`, `LGCoeffPeriods`), with the geometric input `LiouvilleNormalForm` as in part (i).; `det_lg_allorders`: Dunster's theorem and Lemma `lem:det-lg-coeff`(b), (c) are hypotheses (`DunsterLG`, `LGCoeffPeriods`); `D` is continuous (it is entire). |
| `eq:lg-log` | 6989 | `K3Atoms.DetLGOrder.det_lg_allorders` | K3Atoms.DetLGOrder | `det_lg_allorders`: Dunster's theorem and Lemma `lem:det-lg-coeff`(b), (c) are hypotheses (`DunsterLG`, `LGCoeffPeriods`); `D` is continuous (it is entire). |
| `eq:lg-allorders` | 6997 | `K3Atoms.DetLGOrder.lgOrder_of_dunster`, `K3Atoms.DetLGOrder.det_lg_allorders` | K3Atoms.DetLGOrder | `lgOrder_of_dunster`: Dunster's theorem and Lemma `lem:det-lg-coeff`(b), (c) are hypotheses (`DunsterLG`, `LGCoeffPeriods`), with the geometric input `LiouvilleNormalForm` as in part (i).; `det_lg_allorders`: Dunster's theorem and Lemma `lem:det-lg-coeff`(b), (c) are hypotheses (`DunsterLG`, `LGCoeffPeriods`); `D` is continuous (it is entire). |
| `eq:lg-V` | 7041 | `K3Atoms.DetLG.totalVar`, `K3Atoms.DetLG.LiouvilleNormalForm.V` | K3Atoms.DetLG |  |
| `lem:det-mellin` | 7271 | `K3Atoms.HWKB.tendsto_logCanonProd_of_wkb`, `K3Atoms.HWKB.voros_of_wkb`, `K3Atoms.HWKB.logCanonProd_sub_eventuallyEq_of_wkb`, `K3Atoms.HWKB.isBigO_logCanonProd_of_wkb`, `K3Atoms.HWKB.WKBLead.coeffs_core`, `K3Atoms.HWKB.WKBLead.toHypBase`, `K3Atoms.HWKB.WKBLead.coeffs`, `K3Atoms.HWKB.WKBLead.toHyp`, `K3Atoms.HWKB.HypWKB.coeffs`, `K3Atoms.HWKB.HypWKB.toHyp`, `K3Atoms.HWKB.DetAsymp.ofWKBLead`, `K3Atoms.HWKB.DetAsymp.ofWKB` | K3Atoms.HWKBVoros, K3Atoms.HWKBVorosNoCont, K3Atoms.HWKB | `voros_of_wkb`: the continuation of `ζ_D` and the sector hypothesis are inputs, as for `voros_dictionary`; the WKB form of `D` enters only at leading order. |

### C.2 The Stokes jump on the ray

| Reference | v3 line | Lean declaration(s) | Module | Caveat |
|---|---|---|---|---|
| `thm:det-stokes` | 8056 | `K3Atoms.DetBorelStep.BorelStrip.eqOn`, `K3Atoms.DetBorelStep.BorelStrip.eqOn_of_sectorial`, `K3Atoms.DetBorelStep.BorelStrip.tendsto_lateral_plus`, `K3Atoms.DetBorelStep.BorelStrip.tendsto_lateral_minus`, `K3Atoms.DetBorelStep.lateral_jump`, `K3Atoms.DetBorelStep.slice_jump` | K3Atoms.DetBorelStep | `eqOn`: the continuation of the Borel transform (`BorelSector`) and the representation in one direction (`BorelStrip`) are hypotheses.; `eqOn_of_sectorial`: the continuation of the Borel transform (`BorelSector`) and the representation in one direction (`BorelStrip`) are hypotheses.; `tendsto_lateral_plus`: the continuation of the Borel transform and the representation in one direction are hypotheses.; `tendsto_lateral_minus`: as `tendsto_lateral_plus`.; `lateral_jump`: the continuations of the Borel transforms and the representations in one direction are hypotheses; the relation between `gp` and `gm` is the `T`-system.; `slice_jump`: the continuations of the Borel transform (Theorem `thm:det-stokes`(i)) and the representations in one direction are hypotheses; the relation between `gp` and `gm` is a hypothesis here (it is the `T`-system of `K3Atoms.DetTSystem` with the reflection). |
| `eq:sr-sum` | 8072 | `K3Atoms.DetBorelStep.BorelStrip.eqOn`, `K3Atoms.DetBorelStep.BorelStrip.eqOn_of_sectorial` | K3Atoms.DetBorelStep | `eqOn`: the continuation of the Borel transform (`BorelSector`) and the representation in one direction (`BorelStrip`) are hypotheses.; `eqOn_of_sectorial`: the continuation of the Borel transform (`BorelSector`) and the representation in one direction (`BorelStrip`) are hypotheses. |
| `eq:sr-jump` | 8084 | `K3Atoms.DetBorelStep.BorelStrip.tendsto_lateral_plus`, `K3Atoms.DetBorelStep.BorelStrip.tendsto_lateral_minus`, `K3Atoms.DetBorelStep.lateral_jump`, `K3Atoms.DetBorelStep.slice_jump` | K3Atoms.DetBorelStep | `tendsto_lateral_plus`: the continuation of the Borel transform and the representation in one direction are hypotheses.; `tendsto_lateral_minus`: as `tendsto_lateral_plus`.; `lateral_jump`: the continuations of the Borel transforms and the representations in one direction are hypotheses; the relation between `gp` and `gm` is the `T`-system.; `slice_jump`: the continuations of the Borel transform (Theorem `thm:det-stokes`(i)) and the representations in one direction are hypotheses; the relation between `gp` and `gm` is a hypothesis here (it is the `T`-system of `K3Atoms.DetTSystem` with the reflection). |

## Beyond the paper

| Lean declaration | Module | Related v3 passage | Caveat |
|---|---|---|---|
| `K3Atoms.BesselK0Gap.arc_integral` | K3Atoms.BesselK0Gap | cf. `lem:gap-monotone`, l. 1512 |  |
| `K3Atoms.BesselK0Gap.exists_gap` | K3Atoms.BesselK0Gap | cf. `lem:gap-monotone`, l. 1512 |  |
| `K3Atoms.BesselK0Gap.exists_gap_lift` | K3Atoms.BesselK0Gap | cf. `lem:gap-monotone`, l. 1512 |  |
| `K3Atoms.BesselK0Gap.exists_lift` | K3Atoms.BesselK0Gap | cf. `lem:gap-monotone`, l. 1512 |  |
| `K3Atoms.BesselK0Gap.exists_norm_gapS_sub_one_le` | K3Atoms.BesselK0Gap | cf. `lem:gap-monotone`, l. 1512 |  |
| `K3Atoms.BesselK0Gap.exists_tendsto_sub_of_tendsto_exp` | K3Atoms.BesselK0Gap | cf. `lem:gap-monotone`, l. 1512 |  |
| `K3Atoms.BesselK0Gap.gapRho` | K3Atoms.BesselK0Gap | cf. `lem:gap-monotone`, l. 1512 |  |
| `K3Atoms.BesselK0Gap.gapS` | K3Atoms.BesselK0Gap | cf. `lem:gap-monotone`, l. 1512 |  |
| `K3Atoms.BesselK0Gap.gap_sub_eq_besselK₀` | K3Atoms.BesselK0Gap | cf. `lem:gap-monotone`, l. 1512 |  |
| `K3Atoms.BesselK0Gap.rect_relation` | K3Atoms.BesselK0Gap | cf. `lem:gap-monotone`, l. 1512 |  |
| `K3Atoms.BesselK0Input.continuousOn_gapF` | K3Atoms.BesselK0Input | cf. `lem:gap-monotone`, l. 1512 |  |
| `K3Atoms.BesselK0Input.continuousOn_gapF'` | K3Atoms.BesselK0Input | cf. `lem:gap-monotone`, l. 1512 |  |
| `K3Atoms.BesselK0Input.gapF` | K3Atoms.BesselK0Input | cf. `lem:gap-monotone`, l. 1512 |  |
| `K3Atoms.BesselK0Input.gapF_asymp` | K3Atoms.BesselK0Input | cf. `lem:gap-monotone`, l. 1512 |  |
| `K3Atoms.BesselK0Input.gapF_eq` | K3Atoms.BesselK0Input | cf. `lem:gap-monotone`, l. 1512 |  |
| `K3Atoms.GapMonotone.K0Input.ofBessel` | K3Atoms.BesselK0Input | cf. `lem:gap-monotone`, l. 1512 |  |
| `K3Atoms.CYIndec.cy_indec_of_domain` | K3Atoms.CYIndec | cf. `lem:CY-indec`, l. 2379 |  |
| `K3Atoms.CYIndec.toyA2_not_orthogonal` | K3Atoms.CYIndec | cf. l. 2390–2396 |  |
| `K3Atoms.CYIndec.toyA2_not_serre` | K3Atoms.CYIndec | cf. l. 2390–2396 |  |
| `K3Atoms.CYIndec.toyPt_cy_indec` | K3Atoms.CYIndec | cf. `lem:CY-indec`, l. 2379 |  |
| `K3Atoms.DetJumps.DetJumpData.ConjJumpsAt.exp` | K3Atoms.ConjJumps | cf. `conj:jumps`, l. 6302 |  |
| `K3Atoms.DetJumps.DetJumpData.ConjJumpsExpAt` | K3Atoms.ConjJumps | cf. `conj:jumps`, l. 6302 |  |
| `K3Atoms.DetJumps.DetJumpData.GenericAt` | K3Atoms.ConjJumps | cf. `conj:jumps`, l. 6302 |  |
| `K3Atoms.DetJumps.DetJumpData.activeClasses_rhs_eq_of_forall` | K3Atoms.ConjJumps | cf. `conj:jumps`, l. 6302 |  |
| `K3Atoms.DetJumps.DetJumpData.conjJumps_iff_of_generic` | K3Atoms.ConjJumps | cf. `conj:jumps`, l. 6302 |  |
| `K3Atoms.DetJumps.DetJumpData.supersededRHS` | K3Atoms.ConjJumps | cf. `conj:jumps`, l. 6302 |  |
| `K3Atoms.DetJumps.DetJumpData.supersededRHS_eq_half` | K3Atoms.ConjJumps | cf. `conj:jumps`, l. 6302 |  |
| `K3Atoms.DetJumps.DetJumpData.superseded_inconsistent` | K3Atoms.ConjJumps | cf. `conj:jumps`, l. 6302 |  |
| `K3Atoms.DetJumps.jumpToy` | K3Atoms.ConjJumps | cf. `conj:jumps`, l. 6302 |  |
| `K3Atoms.DetJumps.jumpToy_conj` | K3Atoms.ConjJumps | cf. `conj:jumps`, l. 6302 |  |
| `K3Atoms.DetJumps.toyData'_not_conj` | K3Atoms.ConjJumps | cf. `conj:jumps`, l. 6302 |  |
| `K3Atoms.DetJumps.toyData_conj` | K3Atoms.ConjJumps | cf. `conj:jumps`, l. 6302 |  |
| `K3Atoms.CubicKTheory.FL_eq` | K3Atoms.CubicKTheory | cf. l. 4082–4083 |  |
| `K3Atoms.CubicKTheory.PL_eq` | K3Atoms.CubicKTheory | cf. l. 4108–4110 |  |
| `K3Atoms.CubicKTheory.chOL_spec` | K3Atoms.CubicKTheory | — |  |
| `K3Atoms.CubicKTheory.chi_xi_O1` | K3Atoms.CubicKTheory | cf. l. 4055–4058 |  |
| `K3Atoms.CubicKTheory.iotaO_eq` | K3Atoms.CubicKTheory | cf. l. 4065–4068 |  |
| `K3Atoms.CubicKTheory.iotaO_mem` | K3Atoms.CubicKTheory | cf. l. 4065–4068 |  |
| `K3Atoms.CubicKTheory.lam1` | K3Atoms.CubicKTheory | cf. l. 2789–2791 |  |
| `K3Atoms.CubicKTheory.lam1_eq` | K3Atoms.CubicKTheory | cf. l. 2789–2791 |  |
| `K3Atoms.CubicKTheory.lam2` | K3Atoms.CubicKTheory | cf. l. 2789–2791 |  |
| `K3Atoms.CubicKTheory.lam2_eq` | K3Atoms.CubicKTheory | cf. l. 2789–2791 |  |
| `K3Atoms.CubicKTheory.lam_mem` | K3Atoms.CubicKTheory | cf. l. 2789–2791 |  |
| `K3Atoms.CubicKTheory.todd4` | K3Atoms.CubicKTheory | — |  |
| `K3Atoms.CubicKTheory.todd4_spec` | K3Atoms.CubicKTheory | — |  |
| `K3Atoms.DetAmbiguity.analyticOrderNatAt_eq` | K3Atoms.DetAmbiguity | cf. l. 4839–4841 |  |
| `K3Atoms.DetAmbiguity.det_ambiguity_of_lt` | K3Atoms.DetAmbiguity | cf. `lem:det-ambiguity`, l. 4949 |  |
| `K3Atoms.DetAmbiguity.exists_hadamard` | K3Atoms.DetAmbiguity | cf. l. 4840–4843 |  |
| `K3Atoms.DetBetaBound.Gamma_three_quarters_le` | K3Atoms.DetBetaBound | cf. `lem:det-lg-eff`, l. 9169 |  |
| `K3Atoms.DetBetaBound.betaConst` | K3Atoms.DetBetaBound | cf. `lem:det-lg-eff`, l. 9169 |  |
| `K3Atoms.DetBetaBound.betaConst_eq` | K3Atoms.DetBetaBound | cf. `lem:det-lg-eff`, l. 9169 |  |
| `K3Atoms.DetBetaBound.betaConst_le` | K3Atoms.DetBetaBound | cf. `lem:det-lg-eff`, l. 9169 |  |
| `K3Atoms.DetBetaBound.betaIntegral_eq` | K3Atoms.DetBetaBound | cf. `lem:det-lg-eff`, l. 9169 |  |
| `K3Atoms.DetBetaContiguous.betaLM` | K3Atoms.DetBetaContiguous | cf. `thm:det-lg`, l. 6978 |  |
| `K3Atoms.DetBetaContiguous.betaLM_contig_one` | K3Atoms.DetBetaContiguous | cf. `thm:det-lg`, l. 6978 |  |
| `K3Atoms.DetBetaContiguous.betaLM_contig_two` | K3Atoms.DetBetaContiguous | cf. `thm:det-lg`, l. 6978 |  |
| `K3Atoms.DetBetaContiguous.contig_unique` | K3Atoms.DetBetaContiguous | cf. `thm:det-lg`, l. 6978 |  |
| `K3Atoms.DetBetaContiguous.loopInt` | K3Atoms.DetBetaContiguous | cf. `thm:det-lg`, l. 6978 |  |
| `K3Atoms.DetBetaContiguous.loopInt_eq_betaLM` | K3Atoms.DetBetaContiguous | cf. `thm:det-lg`, l. 6978 |  |
| `K3Atoms.DetBetaContiguous.loop_eq_beta` | K3Atoms.DetBetaContiguous | cf. `thm:det-lg`, l. 6978 | (R1), (R2) and (S) for the loop periods (the contour part) are hypotheses. |
| `K3Atoms.DetTSystem.Zp_polar` | K3Atoms.DetBohrSommerfeld | cf. `cor:det-bs`, l. 7785 |  |
| `K3Atoms.DetTSystem.Zp_wall` | K3Atoms.DetBohrSommerfeld | cf. `cor:det-bs`, l. 7785 |  |
| `K3Atoms.DetTSystem.aBS` | K3Atoms.DetBohrSommerfeld | cf. `cor:det-bs`, l. 7785 |  |
| `K3Atoms.DetTSystem.action` | K3Atoms.DetBohrSommerfeld | cf. `cor:det-bs`, l. 7785 |  |
| `K3Atoms.DetTSystem.bohrSommerfeld_of_eq_zero` | K3Atoms.DetBohrSommerfeld | cf. `cor:det-bs`, l. 7785 |  |
| `K3Atoms.DetTSystem.location_of_eq_zero` | K3Atoms.DetBohrSommerfeld | cf. `cor:det-bs`, l. 7785 |  |
| `K3Atoms.DetTSystem.location_of_eq_zero_one` | K3Atoms.DetBohrSommerfeld | cf. `cor:det-bs`, l. 7785 |  |
| `K3Atoms.DetTSystem.norm_Zp_sub_le_of_eq_zero` | K3Atoms.DetBohrSommerfeld | cf. `cor:det-bs`, l. 7785 |  |
| `K3Atoms.DetTSystem.re_Zp_polar` | K3Atoms.DetBohrSommerfeld | cf. `cor:det-bs`, l. 7785 |  |
| `K3Atoms.DetBorelStep.BorelSector` | K3Atoms.DetBorelStep | cf. `thm:det-stokes`, l. 8056 |  |
| `K3Atoms.DetBorelStep.BorelStrip` | K3Atoms.DetBorelStep | cf. `prop:det-borel`, l. 7361; `thm:det-stokes`, l. 8056 |  |
| `K3Atoms.DetBorelStep.SectorialExpansion` | K3Atoms.DetBorelStep | cf. `thm:det-stokes`, l. 8056 |  |
| `K3Atoms.DetCensusWall.census_beta` | K3Atoms.DetCensusBeta | cf. `thm:det-census`, l. 9321 |  |
| `K3Atoms.DetCensusWall.wall_census_beta` | K3Atoms.DetCensusBeta | cf. `prop:det-zeros-eff`, l. 9240 |  |
| `K3Atoms.DetCensusWall.EffBound` | K3Atoms.DetCensusChart | cf. `lem:det-lg-eff`, l. 9169 |  |
| `K3Atoms.DetCensusWall.Phi` | K3Atoms.DetCensusChart | cf. `prop:det-zeros-eff`, l. 9240 |  |
| `K3Atoms.DetCensusWall.Phi_Psi` | K3Atoms.DetCensusChart | cf. `prop:det-zeros-eff`, l. 9240 |  |
| `K3Atoms.DetCensusWall.Psi` | K3Atoms.DetCensusChart | cf. `prop:det-zeros-eff`, l. 9240 |  |
| `K3Atoms.DetCensusWall.Psi_Phi` | K3Atoms.DetCensusChart | cf. `prop:det-zeros-eff`, l. 9240 |  |
| `K3Atoms.DetCensusWall.Zm_rot_eq_Phi` | K3Atoms.DetCensusChart | cf. `prop:det-zeros-eff`, l. 9240 |  |
| `K3Atoms.DetCensusWall.arg_Psi_mem` | K3Atoms.DetCensusChart | cf. `prop:det-zeros-eff`, l. 9240 |  |
| `K3Atoms.DetCensusWall.census` | K3Atoms.DetCensusChart | cf. `thm:det-census`, l. 9321; `prop:det-zeros-eff`, l. 9240 |  |
| `K3Atoms.DetCensusWall.div_kap_quadrant` | K3Atoms.DetCensusChart | cf. `prop:det-zeros-eff`, l. 9240 |  |
| `K3Atoms.DetCensusWall.hasDerivAt_Phi` | K3Atoms.DetCensusChart | cf. `prop:det-zeros-eff`, l. 9240 |  |
| `K3Atoms.DetCensusWall.im_Phi_neg` | K3Atoms.DetCensusChart | cf. `prop:det-zeros-eff`, l. 9240 |  |
| `K3Atoms.DetCensusWall.ne_zero_of_sector` | K3Atoms.DetCensusChart | cf. `lem:det-lg-eff`, l. 9169 |  |
| `K3Atoms.DetCensusWall.rhoW` | K3Atoms.DetCensusChart | cf. `prop:det-zeros-eff`, l. 9240 |  |
| `K3Atoms.DetCensusWall.wall_census` | K3Atoms.DetCensusChart | cf. `prop:det-zeros-eff`, l. 9240; `thm:det-census`, l. 9321 |  |
| `K3Atoms.DetCensusWall.wall_level` | K3Atoms.DetCensusChart | cf. `prop:det-zeros-eff`, l. 9240; `cor:det-bs`, l. 7785 |  |
| `K3Atoms.DetCensusWall.wall_zero_mem_level` | K3Atoms.DetCensusChart | cf. `prop:det-zeros-eff`, l. 9240 |  |
| `K3Atoms.DetCensusCore.census_rouche` | K3Atoms.DetCensusCore | cf. `prop:det-zeros-eff`, l. 9240 |  |
| `K3Atoms.DetCensusCore.census_rouche_of_bound` | K3Atoms.DetCensusCore | cf. `prop:det-zeros-eff`, l. 9240 |  |
| `K3Atoms.DetCensusCore.margin_two_mul` | K3Atoms.DetCensusCore | cf. `prop:det-zeros-eff`, l. 9240 |  |
| `K3Atoms.DetCensusCore.norm_exp_neg_sub_one_ge` | K3Atoms.DetCensusCore | cf. `prop:det-zeros-eff`, l. 9240 |  |
| `K3Atoms.DetCensusEta.eta` | K3Atoms.DetCensusEta | cf. `prop:det-zeros-eff`, l. 9240 |  |
| `K3Atoms.DetCensusEta.eta_antitone` | K3Atoms.DetCensusEta | cf. `prop:det-zeros-eff`, l. 9240 |  |
| `K3Atoms.DetCensusEta.eta_eq` | K3Atoms.DetCensusEta | cf. `prop:det-zeros-eff`, l. 9240 |  |
| `K3Atoms.DetCensusEta.eta_lt` | K3Atoms.DetCensusEta | cf. `prop:det-zeros-eff`, l. 9240 |  |
| `K3Atoms.DetCensusEta.eta_one_lt` | K3Atoms.DetCensusEta | cf. `prop:det-zeros-eff`, l. 9240 |  |
| `K3Atoms.DetCensusEta.hbar` | K3Atoms.DetCensusEta | cf. `lem:det-lg-eff`, l. 9169 |  |
| `K3Atoms.DetCensusEta.hbar_mono` | K3Atoms.DetCensusEta | cf. `lem:det-lg-eff`, l. 9169 |  |
| `K3Atoms.DetCensusEta.rhoBar` | K3Atoms.DetCensusEta | cf. `lem:det-lg-eff`, l. 9169 |  |
| `K3Atoms.DetCensusEta.rhoBar_antitone` | K3Atoms.DetCensusEta | cf. `lem:det-lg-eff`, l. 9169 |  |
| `K3Atoms.DetCensusEta.rhoBar_rho0_lt` | K3Atoms.DetCensusEta | cf. `prop:det-zeros-eff`, l. 9240 |  |
| `K3Atoms.DetCensusWall.level_of_small` | K3Atoms.DetCensusLocate | cf. `prop:det-zeros-eff`, l. 9240 |  |
| `K3Atoms.DetCensusWall.one_le_of_near` | K3Atoms.DetCensusLocate | cf. `prop:det-zeros-eff`, l. 9240 |  |
| `K3Atoms.DetCensusWall.strip_lower` | K3Atoms.DetCensusLocate | cf. `prop:det-zeros-eff`, l. 9240 |  |
| `K3Atoms.DetCensusWall.cpow_five_quarter_inj` | K3Atoms.DetCensusWall | cf. `prop:det-zeros-eff`, l. 9240 |  |
| `K3Atoms.DetCensusWall.disjoint_of_mapsTo` | K3Atoms.DetCensusWall | cf. `prop:det-zeros-eff`, l. 9240 |  |
| `K3Atoms.DetCensusWall.injective_of_mem_disjoint` | K3Atoms.DetCensusWall | cf. `thm:det-census`, l. 9321 |  |
| `K3Atoms.DetCensusWall.leadingChart_injOn` | K3Atoms.DetCensusWall | cf. `prop:det-zeros-eff`, l. 9240 |  |
| `K3Atoms.DetCensusWall.mapsTo_ball_of_deriv_le` | K3Atoms.DetCensusWall | cf. `prop:det-zeros-eff`, l. 9240 |  |
| `K3Atoms.DetCensusWall.one_add_exp_neg_eq` | K3Atoms.DetCensusWall | cf. `prop:det-zeros-eff`, l. 9240 |  |
| `K3Atoms.DetCensusWall.wallCentre` | K3Atoms.DetCensusWall | cf. `prop:det-zeros-eff`, l. 9240 |  |
| `K3Atoms.DetCensusWall.wall_balls_disjoint` | K3Atoms.DetCensusWall | cf. `prop:det-zeros-eff`, l. 9240 |  |
| `K3Atoms.DetCensusWall.wall_deriv_margin` | K3Atoms.DetCensusWall | cf. `prop:det-zeros-eff`, l. 9240 |  |
| `K3Atoms.DetCensusWall.wall_rouche` | K3Atoms.DetCensusWall | cf. `prop:det-zeros-eff`, l. 9240; `cor:det-bs`, l. 7785 |  |
| `K3Atoms.DetCensusWall.wall_rouche_comp` | K3Atoms.DetCensusWall | cf. `prop:det-zeros-eff`, l. 9240; `cor:det-bs`, l. 7785 |  |
| `K3Atoms.DetDiscM.cos_pos_of_sin` | K3Atoms.DetDiscM | — |  |
| `K3Atoms.DetDiscM.disc_harmonic_step` | K3Atoms.DetDiscM | — | the maximum principle is a hypothesis (`hmax`). |
| `K3Atoms.DetDiscM.exists_branch` | K3Atoms.DetDiscM | — |  |
| `K3Atoms.DetDiscM.zn_eq_loop` | K3Atoms.DetDiscM | cf. `thm:det-lg`, l. 6978 | (R1), (R2) and (S) for the loop periods (the contour part) are hypotheses. |
| `K3Atoms.DetDiscM.zn_zero` | K3Atoms.DetDiscM | cf. `thm:det-lg`, l. 6978 |  |
| `K3Atoms.DetLG.LGPair` | K3Atoms.DetLG | cf. `prop:det-log2`, l. 5791 |  |
| `K3Atoms.DetLG.LGPair.norm_rho_le` | K3Atoms.DetLG | cf. `prop:det-log2`, l. 5791 |  |
| `K3Atoms.DetLG.LGPair.wronskian_eq_rho` | K3Atoms.DetLG | cf. `prop:det-log2`, l. 5791 |  |
| `K3Atoms.DetLG.LiouvilleNormalForm` | K3Atoms.DetLG | cf. `lem:det-strip`, l. 5717; `prop:det-log2`, l. 5791 |  |
| `K3Atoms.DetLG.LiouvilleNormalForm.det_lg` | K3Atoms.DetLG | cf. `prop:det-log2`, l. 5791 |  |
| `K3Atoms.DetLG.LiouvilleNormalForm.det_log` | K3Atoms.DetLG | cf. `prop:det-log2`, l. 5791 |  |
| `K3Atoms.DetLG.LiouvilleNormalForm.det_ne_zero` | K3Atoms.DetLG | cf. `prop:det-log2`, l. 5791 |  |
| `K3Atoms.DetLG.LiouvilleNormalForm.exists_log_pos` | K3Atoms.DetLG | cf. `prop:det-log2`, l. 5791 |  |
| `K3Atoms.DetLG.VolterraLG` | K3Atoms.DetLG | cf. `prop:det-log2`, l. 5791 |  |
| `K3Atoms.DetLG.cpow_scaling` | K3Atoms.DetLG | cf. `prop:det-log2`, l. 5791 |  |
| `K3Atoms.DetLG.exp_three_pi_div_five_div_I` | K3Atoms.DetLG | cf. `prop:det-log2`, l. 5791 |  |
| `K3Atoms.DetLG.integral_sub_mul_rpow` | K3Atoms.DetLG | cf. `eq:det-zeta0`, l. 4994 |  |
| `K3Atoms.DetLG.norm_rhoOf_le` | K3Atoms.DetLG | cf. `prop:det-log2`, l. 5791 |  |
| `K3Atoms.DetLG.wronskian_liouville` | K3Atoms.DetLG | cf. `prop:det-log2`, l. 5791 |  |
| `K3Atoms.HWKB.WKBLead.ofLG` | K3Atoms.DetLG | cf. `prop:det-log2`, l. 5791 | replaces the hypothesis `WKBLead` ((H_WKB) of the first v3 upload, at leading order) by the two inputs `VolterraLG` and `LiouvilleNormalForm`, which v3 proves. |
| `K3Atoms.DetLG.contour_beta` | K3Atoms.DetLGBeta | cf. `eq:beta-period`, l. 4305; `eq:det-singlecycle`, l. 5339 |  |
| `K3Atoms.DetLG.exp_neg_pi_div_four_mul_neg_I` | K3Atoms.DetLGBeta | cf. `eq:det-singlecycle`, l. 5339 |  |
| `K3Atoms.DetLG.exp_neg_three_pi_div_four_mul` | K3Atoms.DetLGBeta | cf. `eq:det-singlecycle`, l. 5339 |  |
| `K3Atoms.DetTSystem.Ktil` | K3Atoms.DetLGExt | cf. `eq:lg-Kreal`, l. 7666 |  |
| `K3Atoms.DetTSystem.LGOrder` | K3Atoms.DetLGExt | cf. `thm:det-lg`, l. 6978 |  |
| `K3Atoms.DetTSystem.LGOrder.exists_real` | K3Atoms.DetLGExt | cf. `eq:lg-Kreal`, l. 7666 |  |
| `K3Atoms.DetTSystem.LGOrder.ktil_eq` | K3Atoms.DetLGExt | cf. `eq:lg-Kreal`, l. 7666; `thm:det-twoterm`, l. 7622 |  |
| `K3Atoms.DetTSystem.LGOrder.mirror_eq` | K3Atoms.DetLGExt | cf. `thm:det-twoterm`, l. 7622; `lem:det-reflection`, l. 5432 |  |
| `K3Atoms.DetTSystem.LGOrder.ofLiouville` | K3Atoms.DetLGExt | cf. `thm:det-lg`, l. 6978 |  |
| `K3Atoms.DetTSystem.LGOrder.toLGExt` | K3Atoms.DetLGExt | cf. `eq:lg-ext`, l. 7674; `thm:det-twoterm`, l. 7622 |  |
| `K3Atoms.DetTSystem.coeff_eq_zero_of_bound` | K3Atoms.DetLGExt | cf. `thm:det-twoterm`, l. 7622 |  |
| `K3Atoms.DetTSystem.eq_zero_iff_of_order` | K3Atoms.DetLGExt | cf. `cor:det-bs`, l. 7785 |  |
| `K3Atoms.DetTSystem.threeterm_of_order` | K3Atoms.DetLGExt | cf. `thm:det-twoterm`, l. 7622 |  |
| `K3Atoms.DetTSystem.twoterm_of_order` | K3Atoms.DetLGExt | cf. `thm:det-twoterm`, l. 7622 |  |
| `K3Atoms.DetLG.liouville_hasDerivAt` | K3Atoms.DetLGLiouville | cf. `lem:det-strip`, l. 5717 |  |
| `K3Atoms.DetLG.liouville_hasDerivAt'` | K3Atoms.DetLGLiouville | cf. `lem:det-strip`, l. 5717 |  |
| `K3Atoms.DetLG.liouville_line` | K3Atoms.DetLGLiouville | cf. `lem:det-strip`, l. 5717 |  |
| `K3Atoms.DetLG.liouville_ode_iff` | K3Atoms.DetLGLiouville | cf. `lem:det-strip`, l. 5717 |  |
| `K3Atoms.DetLG.mul_cpow_scale` | K3Atoms.DetLGLiouville | cf. `prop:det-log2`, l. 5791 |  |
| `K3Atoms.DetLG.scaleE` | K3Atoms.DetLGLiouville | cf. `prop:det-log2`, l. 5791 |  |
| `K3Atoms.DetLG.scale_hasDerivAt` | K3Atoms.DetLGLiouville | cf. `prop:det-log2`, l. 5791 |  |
| `K3Atoms.DetLG.scale_wronskian` | K3Atoms.DetLGLiouville | cf. `prop:det-log2`, l. 5791 |  |
| `K3Atoms.DetLG.schwarzian_eq` | K3Atoms.DetLGLiouville | cf. `lem:det-strip`, l. 5717 |  |
| `K3Atoms.DetLGOrder.DunsterLG` | K3Atoms.DetLGOrder | cf. `thm:det-lg`, l. 6978; `lem:det-lg-coeff`, l. 7144 |  |
| `K3Atoms.DetLGOrder.DunsterPair` | K3Atoms.DetLGOrder | cf. `thm:det-lg`, l. 6978 |  |
| `K3Atoms.DetLGOrder.LGCoeffPeriods` | K3Atoms.DetLGOrder | cf. `lem:det-lg-coeff`, l. 7144 |  |
| `K3Atoms.DetLGOrder.det_eq_dunster` | K3Atoms.DetLGOrder | cf. `thm:det-lg`, l. 6978 |  |
| `K3Atoms.DetLGOrder.eq_zero_iff_of_dunster` | K3Atoms.DetLGOrder | cf. `cor:det-bs`, l. 7785 | Dunster's theorem and Lemma `lem:det-lg-coeff`(b), (c) are hypotheses. |
| `K3Atoms.DetLGOrder.sum_periods` | K3Atoms.DetLGOrder | cf. `thm:det-lg`, l. 6978; `lem:det-lg-coeff`, l. 7144 |  |
| `K3Atoms.DetLGOrder.twoterm_of_dunster` | K3Atoms.DetLGOrder | cf. `thm:det-twoterm`, l. 7622 | Dunster's theorem and Lemma `lem:det-lg-coeff`(b), (c) are hypotheses. |
| `K3Atoms.DetLG.exists_sector_of_lg` | K3Atoms.DetLGSector | cf. `prop:det-log2`, l. 5791 | this is the sector hypothesis of the Lean versions of Prop. prop:det-log2 (absent from v3, where it is implicit in the zero data), here derived. |
| `K3Atoms.DetLG.LiouvilleData` | K3Atoms.DetLGStrip | cf. `lem:det-strip`, l. 5717; `eq:beta-period`, l. 4305; `prop:det-log2`, l. 5791 |  |
| `K3Atoms.DetLG.LiouvilleData.isRecessiveBot` | K3Atoms.DetLGStrip | cf. `prop:det-log2`, l. 5791 |  |
| `K3Atoms.DetLG.LiouvilleData.isRecessiveTop` | K3Atoms.DetLGStrip | cf. `prop:det-log2`, l. 5791 |  |
| `K3Atoms.DetLG.LiouvilleData.lineSol_hasDerivAt` | K3Atoms.DetLGStrip | cf. `lem:det-strip`, l. 5717; `prop:det-log2`, l. 5791 |  |
| `K3Atoms.DetLG.LiouvilleData.neg_C_eq` | K3Atoms.DetLGStrip | cf. `eq:beta-period`, l. 4305; `eq:det-singlecycle`, l. 5339 |  |
| `K3Atoms.DetLG.LiouvilleData.neg_mul_C` | K3Atoms.DetLGStrip | cf. `eq:det-singlecycle`, l. 5339 |  |
| `K3Atoms.DetLG.LiouvilleData.ofLG_Z₀` | K3Atoms.DetLGStrip | cf. `eq:det-singlecycle`, l. 5339 | the first upload of v3 read `Z₀(γ₋) = −βe^{iπ/4}a^{5/4}` off a numerical fit; here it follows from the v3 proof of Theorem `thm:det-lg` (Step 5), given `LiouvilleData D`. |
| `K3Atoms.DetLG.LiouvilleData.toRecessiveNormalForm` | K3Atoms.DetLGStrip | cf. `lem:det-strip`, l. 5717; `prop:det-log2`, l. 5791 |  |
| `K3Atoms.DetLG.lgPsi` | K3Atoms.DetLGStrip | cf. `lem:det-strip`, l. 5717 |  |
| `K3Atoms.DetLG.LGPair.eq_of_re_pos` | K3Atoms.DetLGUnique | cf. `prop:det-log2`, l. 5791 |  |
| `K3Atoms.DetLG.RecessiveNormalForm` | K3Atoms.DetLGUnique | cf. `lem:det-strip`, l. 5717; `prop:det-log2`, l. 5791 |  |
| `K3Atoms.DetLG.RecessiveNormalForm.toLiouvilleNormalForm` | K3Atoms.DetLGUnique | cf. `prop:det-log2`, l. 5791 |  |
| `K3Atoms.DetLG.recessive_unique` | K3Atoms.DetLGUnique | cf. `prop:det-log2`, l. 5791 |  |
| `K3Atoms.DetLG.recessive_unique_atBot` | K3Atoms.DetLGUnique | cf. `prop:det-log2`, l. 5791 |  |
| `K3Atoms.DetLG.IsVolterraKernel.exists_fixed` | K3Atoms.DetLGVolterra | cf. `prop:det-log2`, l. 5791 |  |
| `K3Atoms.DetLG.exists_lgHalf` | K3Atoms.DetLGVolterra | cf. `prop:det-log2`, l. 5791 |  |
| `K3Atoms.DetLG.lgKernel` | K3Atoms.DetLGVolterra | cf. `thm:det-lg`, l. 6978 |  |
| `K3Atoms.DetLG.volterraLG` | K3Atoms.DetLGVolterra | cf. `prop:det-log2`, l. 5791 |  |
| `K3Atoms.DetLeastTerm.R_eq` | K3Atoms.DetLeastTerm | cf. `thm:lt-ray`, l. 8686 |  |
| `K3Atoms.DetLeastTerm.leastTerm_bounds` | K3Atoms.DetLeastTerm | cf. `thm:lt-ray`, l. 8686 |  |
| `K3Atoms.DetLeastTerm.leastTerm_ray` | K3Atoms.DetLeastTerm | cf. `thm:lt-ray`, l. 8686 |  |
| `K3Atoms.DetLeastTerm.leastTerm_window` | K3Atoms.DetLeastTerm | cf. `thm:lt-ray`, l. 8686 |  |
| `K3Atoms.DetLeastTerm.no_early_ascent` | K3Atoms.DetLeastTerm | cf. `thm:lt-ray`, l. 8686 | the large-order bound for `k ≥ k₀` (from `cor:sr-largeorder`) is a hypothesis. |
| `K3Atoms.DetLeastTerm.partial_fraction` | K3Atoms.DetLeastTerm | cf. `lem:lt-median`, l. 8509 |  |
| `K3Atoms.DetLeastTerm.subst_q` | K3Atoms.DetLeastTerm | cf. `lem:lt-median`, l. 8509 |  |
| `K3Atoms.DetLeastTermPos.Kslice` | K3Atoms.DetLeastTermPos | cf. `rem:lt-positivity`, l. 8858 |  |
| `K3Atoms.DetLeastTermPos.Kslice_spec` | K3Atoms.DetLeastTermPos | cf. `rem:lt-positivity`, l. 8858 |  |
| `K3Atoms.DetLeastTermPos.a_pos` | K3Atoms.DetLeastTermPos | cf. `rem:lt-positivity`, l. 8858 |  |
| `K3Atoms.DetLeastTermPos.ray_term` | K3Atoms.DetLeastTermPos | cf. `rem:lt-positivity`, l. 8858; `subsec:lg-leastterm`, l. 8435 |  |
| `K3Atoms.DetTSystem.LGOffSlice` | K3Atoms.DetOffSlice | cf. `thm:det-lg-b`, l. 9033 |  |
| `K3Atoms.DetTSystem.LGOffSlice.toLGOrder` | K3Atoms.DetOffSlice | cf. `thm:det-lg-b`, l. 9033 |  |
| `K3Atoms.DetTSystem.SibuyaCauchyB` | K3Atoms.DetOffSlice | cf. `rem:det-b-scope`, l. 9130 |  |
| `K3Atoms.DetTSystem.SibuyaCauchyB.tsystem` | K3Atoms.DetOffSlice | cf. `rem:det-b-scope`, l. 9130 |  |
| `K3Atoms.DetTSystem.SibuyaCauchyB.tsystem_slice` | K3Atoms.DetOffSlice | cf. `rem:det-b-scope`, l. 9130; `lem:det-tsystem`, l. 7579 |  |
| `K3Atoms.DetTSystem.adjWs` | K3Atoms.DetOffSlice | cf. `rem:det-b-scope`, l. 9130 |  |
| `K3Atoms.DetTSystem.detWs` | K3Atoms.DetOffSlice | cf. `rem:det-b-scope`, l. 9130 |  |
| `K3Atoms.DetTSystem.detWs_tsystem` | K3Atoms.DetOffSlice | cf. `rem:det-b-scope`, l. 9130; `lem:det-tsystem`, l. 7579 |  |
| `K3Atoms.DetTSystem.hasDerivAt_Aplus` | K3Atoms.DetOffSlice | cf. `lem:det-R`, l. 8977 |  |
| `K3Atoms.DetTSystem.homog_slice` | K3Atoms.DetOffSlice | cf. `thm:det-lg-b`, l. 9033 |  |
| `K3Atoms.DetTSystem.rotation_rate` | K3Atoms.DetOffSlice | cf. `lem:det-R`, l. 8977 |  |
| `K3Atoms.DetTSystem.step6_ratio` | K3Atoms.DetOffSlice | cf. `thm:det-lg-b`, l. 9033 |  |
| `K3Atoms.DetTSystem.wronskian_normalisation` | K3Atoms.DetOffSlice | cf. `thm:det-lg-b`, l. 9033 |  |
| `K3Atoms.DetPhase.BorelStrip.eqOn_of_sectorial_rot` | K3Atoms.DetPhase | cf. `prop:det-borel-b`, l. 9097; `thm:det-stokes`, l. 8056 | the continued Borel transform (`BorelSector`), the representation in one direction (`BorelStrip`) and the sectorial expansion (`SectorialExpansion`) at the rotated point are hypotheses. |
| `K3Atoms.DetPhase.BorelStrip.eqOn_rot` | K3Atoms.DetPhase | cf. `prop:det-borel-b`, l. 9097; `thm:det-stokes`, l. 8056 | the continued Borel transform (`BorelSector`) and the representation in one direction (`BorelStrip`) at the rotated point are hypotheses. |
| `K3Atoms.DetPhase.Dcov` | K3Atoms.DetPhase | cf. `prop:det-borel-b`, l. 9097; `eq:ob-D`, l. 8937 |  |
| `K3Atoms.DetPhase.Dcov_add_five_pi` | K3Atoms.DetPhase | cf. `prop:det-borel-b`, l. 9097 |  |
| `K3Atoms.DetPhase.Dcov_rot` | K3Atoms.DetPhase | cf. `prop:det-borel-b`, l. 9097 |  |
| `K3Atoms.DetPhase.Dlog_rot` | K3Atoms.DetPhase | cf. `prop:det-borel-b`, l. 9097 |  |
| `K3Atoms.DetPhase.E_rot` | K3Atoms.DetPhase | cf. `prop:det-borel-b`, l. 9097 |  |
| `K3Atoms.DetPhase.LGCover` | K3Atoms.DetPhase | cf. `thm:det-lg-b`, l. 9033 | the Liouville–Green asymptotics are a hypothesis. |
| `K3Atoms.DetPhase.LGCover.Dlog_ne_zero` | K3Atoms.DetPhase | cf. `prop:det-borel-b`, l. 9097 | Theorem `thm:det-lg-b`(i) (`LGCover`) is a hypothesis. |
| `K3Atoms.DetPhase.LGCover.ne_zero` | K3Atoms.DetPhase | cf. `prop:det-borel-b`, l. 9097 | Theorem `thm:det-lg-b`(i) (`LGCover`) is a hypothesis. |
| `K3Atoms.DetPhase.LGCover.ne_zero_sector` | K3Atoms.DetPhase | cf. `prop:det-borel-b`, l. 9097 | Theorem `thm:det-lg-b`(i) at the two phases (`LGCover`) is a hypothesis. |
| `K3Atoms.DetPhase.LGCover.ofRot` | K3Atoms.DetPhase | cf. `thm:det-lg-b`, l. 9033; `prop:det-borel-b`, l. 9097 | Theorem `thm:det-lg-b` at the phase `0` (`LGCover`) is a hypothesis. |
| `K3Atoms.DetPhase.LGCover.two_mul_exp_sub_one_lt` | K3Atoms.DetPhase | cf. `prop:det-borel-b`, l. 9097 |  |
| `K3Atoms.DetPhase.PhaseGeometry` | K3Atoms.DetPhase | cf. `def:det-R`, l. 8950; `prop:det-borel-b`, l. 9097 | the trajectory geometry, the transport by the pull-back and the scaling `s_k[λ²Q] = λ^{1−k}s_k[Q]` are hypotheses. |
| `K3Atoms.DetPhase.PhaseGeometry.RegionChart` | K3Atoms.DetPhase | cf. `lem:det-R`, l. 8977; `prop:det-borel-b`, l. 9097 | the chart `lem:det-R`(a), `π < A − B < 2π` and the symmetry of `A₊` are hypotheses. |
| `K3Atoms.DetPhase.PhaseGeometry.RegionChart.J_eq` | K3Atoms.DetPhase | cf. `prop:det-borel-b`, l. 9097; `lem:det-R`, l. 8977 | the chart `lem:det-R`(a) (`RegionChart`) and the transport of the strips (`PhaseGeometry`) are hypotheses. |
| `K3Atoms.DetPhase.PhaseGeometry.RegionChart.mem_J_iff` | K3Atoms.DetPhase | cf. `prop:det-borel-b`, l. 9097; `lem:det-R`, l. 8977 | the chart `lem:det-R`(a) (`RegionChart`) and the transport of the strips (`PhaseGeometry`) are hypotheses. |
| `K3Atoms.DetPhase.PhaseGeometry.Triangulation` | K3Atoms.DetPhase | cf. `prop:det-borel-b`, l. 9097; `def:det-R`, l. 8950 | [BS, Lemma 10.1] and the countability of the saddle phases are hypotheses. |
| `K3Atoms.DetPhase.PhaseGeometry.Triangulation.J_nonempty` | K3Atoms.DetPhase | cf. `prop:det-borel-b`, l. 9097 | [BS, Lemma 10.1] (`Triangulation`) is a hypothesis. |
| `K3Atoms.DetPhase.PhaseGeometry.Triangulation.mem_J` | K3Atoms.DetPhase | cf. `prop:det-borel-b`, l. 9097 | [BS, Lemma 10.1] (`Triangulation`) is a hypothesis. |
| `K3Atoms.DetPhase.PhaseGeometry.Z_add_five_pi` | K3Atoms.DetPhase | cf. `prop:det-borel-b`, l. 9097 | the transport of the periods by the pull-back is the hypothesis `PhaseGeometry`. |
| `K3Atoms.DetPhase.PhaseGeometry.ZeroStable` | K3Atoms.DetPhase | cf. `prop:det-borel-b`, l. 9097 | the trajectory argument at the phase `0` is a hypothesis. |
| `K3Atoms.DetPhase.PhaseGeometry.ZeroStable.eq_of_isPreconnected` | K3Atoms.DetPhase | cf. `prop:det-borel-b`, l. 9097 | the trajectory argument at the phase `0` (`ZeroStable`) is a hypothesis. |
| `K3Atoms.DetPhase.PhaseGeometry.ZeroStable.eq_of_mem_connectedComponentIn` | K3Atoms.DetPhase | cf. `prop:det-borel-b`, l. 9097 | the trajectory argument at the phase `0` (`ZeroStable`) is a hypothesis. |
| `K3Atoms.DetPhase.PhaseGeometry.ZeroStable.isOpen` | K3Atoms.DetPhase | cf. `prop:det-borel-b`, l. 9097 | the trajectory argument at the phase `0` (`ZeroStable`) is a hypothesis. |
| `K3Atoms.DetPhase.PhaseGeometry.add_int_pi_mem_J` | K3Atoms.DetPhase | cf. `prop:det-borel-b`, l. 9097; `def:det-R`, l. 8950 |  |
| `K3Atoms.DetPhase.PhaseGeometry.height_add_five_pi` | K3Atoms.DetPhase | cf. `prop:det-borel-b`, l. 9097 |  |
| `K3Atoms.DetPhase.PhaseGeometry.height_formula` | K3Atoms.DetPhase | cf. `prop:det-borel-b`, l. 9097; `lem:det-R`, l. 8977 |  |
| `K3Atoms.DetPhase.PhaseGeometry.mem_J_add_five_pi` | K3Atoms.DetPhase | cf. `prop:det-borel-b`, l. 9097 | the transport of the strips by the pull-back is the hypothesis `PhaseGeometry`. |
| `K3Atoms.DetPhase.PhaseGeometry.mem_J_iff_zero_mem` | K3Atoms.DetPhase | cf. `prop:det-borel-b`, l. 9097 |  |
| `K3Atoms.DetPhase.PhaseGeometry.mem_J_rot` | K3Atoms.DetPhase | cf. `prop:det-borel-b`, l. 9097; `def:det-R`, l. 8950 | the transport of the strips by the pull-back is the hypothesis `PhaseGeometry`. |
| `K3Atoms.DetPhase.PhaseGeometry.rep_even` | K3Atoms.DetPhase | cf. `prop:det-borel-b`, l. 9097 |  |
| `K3Atoms.DetPhase.PhaseGeometry.rep_odd` | K3Atoms.DetPhase | cf. `prop:det-borel-b`, l. 9097 |  |
| `K3Atoms.DetPhase.PhaseGeometry.window` | K3Atoms.DetPhase | cf. `lem:det-R`, l. 8977 |  |
| `K3Atoms.DetPhase.PhaseGeometry.window_closure_disjoint` | K3Atoms.DetPhase | cf. `prop:det-borel-b`, l. 9097 |  |
| `K3Atoms.DetPhase.PhaseGeometry.window_iff` | K3Atoms.DetPhase | cf. `prop:det-borel-b`, l. 9097; `lem:det-R`, l. 8977 |  |
| `K3Atoms.DetPhase.Q0_rot` | K3Atoms.DetPhase | cf. `prop:det-borel-b`, l. 9097 |  |
| `K3Atoms.DetPhase.RegionChart.gap_of_connected` | K3Atoms.DetPhase | cf. `prop:det-borel-b`, l. 9097 |  |
| `K3Atoms.DetPhase.SectorialExpansion.unrot` | K3Atoms.DetPhase | cf. `prop:det-borel-b`, l. 9097; `thm:det-lg-b`, l. 9033 |  |
| `K3Atoms.DetPhase.arg_lt_of_near_ray` | K3Atoms.DetPhase | cf. `prop:det-borel-b`, l. 9097 |  |
| `K3Atoms.DetPhase.borelSeries_rot` | K3Atoms.DetPhase | cf. `prop:det-borel-b`, l. 9097 |  |
| `K3Atoms.DetPhase.disc_rot` | K3Atoms.DetPhase | cf. `prop:det-borel-b`, l. 9097 |  |
| `K3Atoms.DetPhase.expansion_rot` | K3Atoms.DetPhase | cf. `prop:det-borel-b`, l. 9097; `thm:det-lg-b`, l. 9033 |  |
| `K3Atoms.DetPhase.gap_of_connected` | K3Atoms.DetPhase | cf. `prop:det-borel-b`, l. 9097 |  |
| `K3Atoms.DetPhase.leading_rot` | K3Atoms.DetPhase | cf. `prop:det-borel-b`, l. 9097 |  |
| `K3Atoms.DetPhase.mem_rayLaplaceDomain_rot` | K3Atoms.DetPhase | cf. `prop:det-borel-b`, l. 9097 |  |
| `K3Atoms.DetPhase.quadDiff_rot` | K3Atoms.DetPhase | cf. `prop:det-borel-b`, l. 9097; `def:det-R`, l. 8950 |  |
| `K3Atoms.DetPhase.rayLaplace_rotB` | K3Atoms.DetPhase | cf. `prop:det-borel-b`, l. 9097 |  |
| `K3Atoms.DetPhase.rot` | K3Atoms.DetPhase | cf. `prop:det-borel-b`, l. 9097 |  |
| `K3Atoms.DetPhase.rot_add` | K3Atoms.DetPhase | cf. `prop:det-borel-b`, l. 9097 |  |
| `K3Atoms.DetPhase.rot_five_pi` | K3Atoms.DetPhase | cf. `prop:det-borel-b`, l. 9097 |  |
| `K3Atoms.DetPhase.rot_pi` | K3Atoms.DetPhase | cf. `prop:det-borel-b`, l. 9097 |  |
| `K3Atoms.DetPhase.term_rot` | K3Atoms.DetPhase | cf. `prop:det-borel-b`, l. 9097 |  |
| `K3Atoms.DetPhase.vertex_add_int_pi` | K3Atoms.DetPhase | cf. `prop:det-borel-b`, l. 9097; `def:det-R`, l. 8950 |  |
| `K3Atoms.DetPhase.vertex_rot` | K3Atoms.DetPhase | cf. `prop:det-borel-b`, l. 9097; `def:det-R`, l. 8950 |  |
| `K3Atoms.DetPositivityExact.Bq_eq_betaRed` | K3Atoms.DetPositivityExact | cf. `rem:lt-positivity`, l. 8858 |  |
| `K3Atoms.DetPositivityExact.Bq_term` | K3Atoms.DetPositivityExact | cf. `rem:lt-positivity`, l. 8858 |  |
| `K3Atoms.DetPositivityExact.Gk` | K3Atoms.DetPositivityExact | cf. `rem:lt-positivity`, l. 8858 |  |
| `K3Atoms.DetPositivityExact.Pk` | K3Atoms.DetPositivityExact | cf. `lem:det-lg-coeff`, l. 7144 |  |
| `K3Atoms.DetPositivityExact.S` | K3Atoms.DetPositivityExact | cf. `lem:det-lg-coeff`, l. 7144 |  |
| `K3Atoms.DetPositivityExact.S_even_eq_sum` | K3Atoms.DetPositivityExact | cf. `lem:det-lg-coeff`, l. 7144 |  |
| `K3Atoms.DetPositivityExact.aSum_of_loops` | K3Atoms.DetPositivityExact | cf. `rem:lt-positivity`, l. 8858; `lem:sr-input`, l. 7959 | (R1), (R2), (S) for the loop periods, the substitution and the linearity of the period are hypotheses. |
| `K3Atoms.DetPositivityExact.a_pos_of_loops` | K3Atoms.DetPositivityExact | cf. `rem:lt-positivity`, l. 8858 | (R1), (R2), (S) for the loop periods, the substitution and the linearity of the period are hypotheses. |
| `K3Atoms.DetPositivityExact.betaSum` | K3Atoms.DetPositivityExact | cf. `rem:lt-positivity`, l. 8858 |  |
| `K3Atoms.DetPositivityExact.betaSum_eq_qOf` | K3Atoms.DetPositivityExact | cf. `rem:lt-positivity`, l. 8858 |  |
| `K3Atoms.DetPositivityExact.betaSum_pos` | K3Atoms.DetPositivityExact | cf. `rem:lt-positivity`, l. 8858 |  |
| `K3Atoms.DetPositivityExact.ev` | K3Atoms.DetPositivityExact | cf. `lem:det-lg-coeff`, l. 7144 |  |
| `K3Atoms.DetPositivityExact.ev_Pk_succ` | K3Atoms.DetPositivityExact | cf. `lem:det-lg-coeff`, l. 7144 |  |
| `K3Atoms.DetPositivityExact.pk` | K3Atoms.DetPositivityExact | cf. `lem:det-lg-coeff`, l. 7144 |  |
| `K3Atoms.DetPositivityExact.pk_rec` | K3Atoms.DetPositivityExact | cf. `lem:det-lg-coeff`, l. 7144 |  |
| `K3Atoms.DetPositivityExact.poch_gamma` | K3Atoms.DetPositivityExact | cf. `rem:lt-positivity`, l. 8858 |  |
| `K3Atoms.DetPositivityExact.riccati_S` | K3Atoms.DetPositivityExact | cf. `lem:det-lg-coeff`, l. 7144 |  |
| `K3Atoms.DetPositivityExact.riccati_unique` | K3Atoms.DetPositivityExact | cf. `lem:det-lg-coeff`, l. 7144 |  |
| `K3Atoms.DetTSystem.StokesJump` | K3Atoms.DetStokesJump | cf. `thm:det-stokes`, l. 8056; `eq:sr-jump`, l. 8084 |  |
| `K3Atoms.DetTSystem.StokesJump.X_real` | K3Atoms.DetStokesJump | cf. `cor:sr-median`, l. 8313 |  |
| `K3Atoms.DetTSystem.StokesJump.exp_jump_eq_conj_form` | K3Atoms.DetStokesJump | cf. `conj:jumps`, l. 6302; `eq:sr-jump`, l. 8084 |  |
| `K3Atoms.DetTSystem.StokesJump.jump_eq_real` | K3Atoms.DetStokesJump | cf. `thm:det-stokes`, l. 8056; `cor:sr-median`, l. 8313 |  |
| `K3Atoms.DetTSystem.StokesJump.jump_sign` | K3Atoms.DetStokesJump | cf. `conj:jumps`, l. 6302 |  |
| `K3Atoms.DetTSystem.StokesJump.re_minus` | K3Atoms.DetStokesJump | cf. `cor:sr-median`, l. 8313 |  |
| `K3Atoms.DetTSystem.StokesJump.re_plus` | K3Atoms.DetStokesJump | cf. `cor:sr-median`, l. 8313 |  |
| `K3Atoms.DetTSystem.StokesJump.sr_median` | K3Atoms.DetStokesJump | cf. `cor:sr-median`, l. 8313; `thm:det-stokes`, l. 8056 |  |
| `K3Atoms.DetTSystem.A_sharp` | K3Atoms.DetStokesOffSlice | cf. `lem:det-reflection`, l. 5432; `rem:det-b-scope`, l. 9130 |  |
| `K3Atoms.DetTSystem.SibuyaCauchyB.cover` | K3Atoms.DetStokesOffSlice | cf. `thm:det-stokes`, l. 8056; `rem:det-b-scope`, l. 9130 |  |
| `K3Atoms.DetTSystem.SibuyaCauchyB.cover_add_five` | K3Atoms.DetStokesOffSlice | cf. `thm:det-stokes`, l. 8056; `rem:det-b-scope`, l. 9130 |  |
| `K3Atoms.DetTSystem.SibuyaCauchyB.cover_tsystem` | K3Atoms.DetStokesOffSlice | cf. `thm:det-stokes`, l. 8056; `rem:det-b-scope`, l. 9130 |  |
| `K3Atoms.DetTSystem.SibuyaCauchyB.d_one_eq_conj_sharp` | K3Atoms.DetStokesOffSlice | cf. `lem:det-reflection`, l. 5432; `cor:sr-median`, l. 8313 |  |
| `K3Atoms.DetTSystem.SibuyaCauchyB.d_three_eq_conj_sharp` | K3Atoms.DetStokesOffSlice | cf. `lem:det-reflection`, l. 5432; `cor:sr-median`, l. 8313 |  |
| `K3Atoms.DetTSystem.SibuyaCauchyB.d_zero_mul_conj_sharp` | K3Atoms.DetStokesOffSlice | cf. `lem:det-reflection`, l. 5432; `cor:sr-median`, l. 8313 |  |
| `K3Atoms.DetTSystem.StokesB.Bq` | K3Atoms.DetStokesOffSlice | cf. `thm:det-stokes`, l. 8056; `rem:det-b-scope`, l. 9130 |  |
| `K3Atoms.DetTSystem.StokesB.Bq_neg_quarter_neg_half` | K3Atoms.DetStokesOffSlice | cf. `thm:det-stokes`, l. 8056; `rem:det-b-scope`, l. 9130 |  |
| `K3Atoms.DetTSystem.StokesB.Bq_quarter_half` | K3Atoms.DetStokesOffSlice | cf. `thm:det-stokes`, l. 8056; `rem:det-b-scope`, l. 9130 |  |
| `K3Atoms.DetTSystem.StokesB.G4_mul_H4` | K3Atoms.DetStokesOffSlice | cf. `thm:det-stokes`, l. 8056; `rem:det-b-scope`, l. 9130 |  |
| `K3Atoms.DetTSystem.StokesB.Gamma_quarter_pow_eight_gt` | K3Atoms.DetStokesOffSlice | cf. `thm:det-stokes`, l. 8056; `rem:det-b-scope`, l. 9130 |  |
| `K3Atoms.DetTSystem.StokesB.betaConst_eq_G4` | K3Atoms.DetStokesOffSlice | cf. `thm:det-stokes`, l. 8056; `rem:det-b-scope`, l. 9130 |  |
| `K3Atoms.DetTSystem.StokesB.betaIntegral_quarter_half` | K3Atoms.DetStokesOffSlice | cf. `thm:det-stokes`, l. 8056; `rem:det-b-scope`, l. 9130 |  |
| `K3Atoms.DetTSystem.StokesB.cMinus` | K3Atoms.DetStokesOffSlice | cf. `thm:det-stokes`, l. 8056; `rem:det-b-scope`, l. 9130 |  |
| `K3Atoms.DetTSystem.StokesB.cMinus_pos` | K3Atoms.DetStokesOffSlice | cf. `thm:det-stokes`, l. 8056; `rem:det-b-scope`, l. 9130 |  |
| `K3Atoms.DetTSystem.StokesB.cPlus` | K3Atoms.DetStokesOffSlice | cf. `thm:det-stokes`, l. 8056; `rem:det-b-scope`, l. 9130 |  |
| `K3Atoms.DetTSystem.StokesB.chamber_lengths_pos` | K3Atoms.DetStokesOffSlice | cf. `thm:det-stokes`, l. 8056; `rem:det-b-scope`, l. 9130 |  |
| `K3Atoms.DetTSystem.StokesB.chamber_lengths_sum` | K3Atoms.DetStokesOffSlice | cf. `thm:det-stokes`, l. 8056; `rem:det-b-scope`, l. 9130 |  |
| `K3Atoms.DetTSystem.StokesB.chi` | K3Atoms.DetStokesOffSlice | cf. `thm:det-stokes`, l. 8056; `rem:det-b-scope`, l. 9130 |  |
| `K3Atoms.DetTSystem.StokesB.chi_ddp_self` | K3Atoms.DetStokesOffSlice | cf. `thm:det-stokes`, l. 8056; `rem:det-b-scope`, l. 9130 |  |
| `K3Atoms.DetTSystem.StokesB.ch₁` | K3Atoms.DetStokesOffSlice | cf. `thm:det-stokes`, l. 8056; `rem:det-b-scope`, l. 9130 |  |
| `K3Atoms.DetTSystem.StokesB.ch₂` | K3Atoms.DetStokesOffSlice | cf. `thm:det-stokes`, l. 8056; `rem:det-b-scope`, l. 9130 |  |
| `K3Atoms.DetTSystem.StokesB.ch₃` | K3Atoms.DetStokesOffSlice | cf. `thm:det-stokes`, l. 8056; `rem:det-b-scope`, l. 9130 |  |
| `K3Atoms.DetTSystem.StokesB.ch₄` | K3Atoms.DetStokesOffSlice | cf. `thm:det-stokes`, l. 8056; `rem:det-b-scope`, l. 9130 |  |
| `K3Atoms.DetTSystem.StokesB.ch₅` | K3Atoms.DetStokesOffSlice | cf. `thm:det-stokes`, l. 8056; `rem:det-b-scope`, l. 9130 |  |
| `K3Atoms.DetTSystem.StokesB.ch₆` | K3Atoms.DetStokesOffSlice | cf. `thm:det-stokes`, l. 8056; `rem:det-b-scope`, l. 9130 |  |
| `K3Atoms.DetTSystem.StokesB.ch₇` | K3Atoms.DetStokesOffSlice | cf. `thm:det-stokes`, l. 8056; `rem:det-b-scope`, l. 9130 |  |
| `K3Atoms.DetTSystem.StokesB.ch₈` | K3Atoms.DetStokesOffSlice | cf. `thm:det-stokes`, l. 8056; `rem:det-b-scope`, l. 9130 |  |
| `K3Atoms.DetTSystem.StokesB.clusterVar` | K3Atoms.DetStokesOffSlice | cf. `thm:det-stokes`, l. 8056; `rem:det-b-scope`, l. 9130 |  |
| `K3Atoms.DetTSystem.StokesB.cluster_A2` | K3Atoms.DetStokesOffSlice | cf. `thm:det-stokes`, l. 8056; `rem:det-b-scope`, l. 9130 |  |
| `K3Atoms.DetTSystem.StokesB.cluster_chambers` | K3Atoms.DetStokesOffSlice | cf. `thm:det-stokes`, l. 8056; `rem:det-b-scope`, l. 9130 |  |
| `K3Atoms.DetTSystem.StokesB.cluster_cross_B_add_pi` | K3Atoms.DetStokesOffSlice | cf. `thm:det-stokes`, l. 8056; `rem:det-b-scope`, l. 9130 |  |
| `K3Atoms.DetTSystem.StokesB.cluster_tsystem` | K3Atoms.DetStokesOffSlice | cf. `thm:det-stokes`, l. 8056; `rem:det-b-scope`, l. 9130; `lem:det-tsystem`, l. 7579 |  |
| `K3Atoms.DetTSystem.StokesB.cover_gaps` | K3Atoms.DetStokesOffSlice | cf. `thm:det-stokes`, l. 8056; `rem:det-b-scope`, l. 9130 |  |
| `K3Atoms.DetTSystem.StokesB.cross_A` | K3Atoms.DetStokesOffSlice | cf. `thm:det-stokes`, l. 8056; `rem:det-b-scope`, l. 9130 |  |
| `K3Atoms.DetTSystem.StokesB.cross_A_add_pi` | K3Atoms.DetStokesOffSlice | cf. `thm:det-stokes`, l. 8056; `rem:det-b-scope`, l. 9130 |  |
| `K3Atoms.DetTSystem.StokesB.cross_A_sub_pi` | K3Atoms.DetStokesOffSlice | cf. `thm:det-stokes`, l. 8056; `rem:det-b-scope`, l. 9130 |  |
| `K3Atoms.DetTSystem.StokesB.cross_A_sub_three_pi` | K3Atoms.DetStokesOffSlice | cf. `thm:det-stokes`, l. 8056; `rem:det-b-scope`, l. 9130 |  |
| `K3Atoms.DetTSystem.StokesB.cross_A_sub_two_pi` | K3Atoms.DetStokesOffSlice | cf. `thm:det-stokes`, l. 8056; `rem:det-b-scope`, l. 9130 |  |
| `K3Atoms.DetTSystem.StokesB.cross_B` | K3Atoms.DetStokesOffSlice | cf. `thm:det-stokes`, l. 8056; `rem:det-b-scope`, l. 9130 |  |
| `K3Atoms.DetTSystem.StokesB.cross_B_add_pi` | K3Atoms.DetStokesOffSlice | cf. `thm:det-stokes`, l. 8056; `rem:det-b-scope`, l. 9130 |  |
| `K3Atoms.DetTSystem.StokesB.cross_B_add_three_pi` | K3Atoms.DetStokesOffSlice | cf. `thm:det-stokes`, l. 8056; `rem:det-b-scope`, l. 9130 |  |
| `K3Atoms.DetTSystem.StokesB.cross_B_add_two_pi` | K3Atoms.DetStokesOffSlice | cf. `thm:det-stokes`, l. 8056; `rem:det-b-scope`, l. 9130 |  |
| `K3Atoms.DetTSystem.StokesB.cross_B_sub_pi` | K3Atoms.DetStokesOffSlice | cf. `thm:det-stokes`, l. 8056; `rem:det-b-scope`, l. 9130 |  |
| `K3Atoms.DetTSystem.StokesB.ddp` | K3Atoms.DetStokesOffSlice | cf. `thm:det-stokes`, l. 8056; `rem:det-b-scope`, l. 9130 |  |
| `K3Atoms.DetTSystem.StokesB.ddp_minus` | K3Atoms.DetStokesOffSlice | cf. `thm:det-stokes`, l. 8056; `rem:det-b-scope`, l. 9130 |  |
| `K3Atoms.DetTSystem.StokesB.ddp_minus_plus` | K3Atoms.DetStokesOffSlice | cf. `thm:det-stokes`, l. 8056; `rem:det-b-scope`, l. 9130 |  |
| `K3Atoms.DetTSystem.StokesB.ddp_neg_minus` | K3Atoms.DetStokesOffSlice | cf. `thm:det-stokes`, l. 8056; `rem:det-b-scope`, l. 9130 |  |
| `K3Atoms.DetTSystem.StokesB.ddp_neg_plus` | K3Atoms.DetStokesOffSlice | cf. `thm:det-stokes`, l. 8056; `rem:det-b-scope`, l. 9130 |  |
| `K3Atoms.DetTSystem.StokesB.ddp_pentagon` | K3Atoms.DetStokesOffSlice | cf. `thm:det-stokes`, l. 8056; `rem:det-b-scope`, l. 9130 |  |
| `K3Atoms.DetTSystem.StokesB.ddp_plus` | K3Atoms.DetStokesOffSlice | cf. `thm:det-stokes`, l. 8056; `rem:det-b-scope`, l. 9130 |  |
| `K3Atoms.DetTSystem.StokesB.eps1_deriv` | K3Atoms.DetStokesOffSlice | cf. `thm:det-stokes`, l. 8056; `rem:det-b-scope`, l. 9130 |  |
| `K3Atoms.DetTSystem.StokesB.eps1_zero` | K3Atoms.DetStokesOffSlice | cf. `thm:det-stokes`, l. 8056; `rem:det-b-scope`, l. 9130 |  |
| `K3Atoms.DetTSystem.StokesB.g_deriv` | K3Atoms.DetStokesOffSlice | cf. `thm:det-stokes`, l. 8056; `rem:det-b-scope`, l. 9130 |  |
| `K3Atoms.DetTSystem.StokesB.hasSum_pole_pair` | K3Atoms.DetStokesOffSlice | cf. `thm:det-stokes`, l. 8056; `rem:det-b-scope`, l. 9130 |  |
| `K3Atoms.DetTSystem.StokesB.m_bounds` | K3Atoms.DetStokesOffSlice | cf. `thm:det-stokes`, l. 8056; `rem:det-b-scope`, l. 9130 |  |
| `K3Atoms.DetTSystem.StokesB.median_iff` | K3Atoms.DetStokesOffSlice | cf. `cor:sr-median`, l. 8313; `rem:det-b-scope`, l. 9130 |  |
| `K3Atoms.DetTSystem.StokesB.median_real_iff` | K3Atoms.DetStokesOffSlice | cf. `cor:sr-median`, l. 8313; `rem:det-b-scope`, l. 9130 |  |
| `K3Atoms.DetTSystem.StokesB.mutA2` | K3Atoms.DetStokesOffSlice | cf. `thm:det-stokes`, l. 8056; `rem:det-b-scope`, l. 9130 |  |
| `K3Atoms.DetTSystem.StokesB.mutA2_iterate_five` | K3Atoms.DetStokesOffSlice | cf. `thm:det-stokes`, l. 8056; `rem:det-b-scope`, l. 9130 |  |
| `K3Atoms.DetTSystem.StokesB.overlap_rays` | K3Atoms.DetStokesOffSlice | cf. `thm:det-stokes`, l. 8056; `rem:det-b-scope`, l. 9130 |  |
| `K3Atoms.DetTSystem.StokesB.pair` | K3Atoms.DetStokesOffSlice | cf. `thm:det-stokes`, l. 8056; `rem:det-b-scope`, l. 9130 |  |
| `K3Atoms.DetTSystem.StokesB.poleCoef` | K3Atoms.DetStokesOffSlice | cf. `thm:det-stokes`, l. 8056; `rem:det-b-scope`, l. 9130 |  |
| `K3Atoms.DetTSystem.StokesB.poleCoef_even` | K3Atoms.DetStokesOffSlice | cf. `thm:det-stokes`, l. 8056; `rem:det-b-scope`, l. 9130 |  |
| `K3Atoms.DetTSystem.StokesB.poleCoef_odd` | K3Atoms.DetStokesOffSlice | cf. `thm:det-stokes`, l. 8056; `rem:det-b-scope`, l. 9130 |  |
| `K3Atoms.DetTSystem.StokesB.ray_mem_persist` | K3Atoms.DetStokesOffSlice | cf. `thm:det-stokes`, l. 8056; `rem:det-b-scope`, l. 9130 |  |
| `K3Atoms.DetTSystem.StokesB.ray_mem_plus` | K3Atoms.DetStokesOffSlice | cf. `thm:det-stokes`, l. 8056; `rem:det-b-scope`, l. 9130 |  |
| `K3Atoms.DetTSystem.StokesB.rays_strictMono` | K3Atoms.DetStokesOffSlice | cf. `thm:det-stokes`, l. 8056; `rem:det-b-scope`, l. 9130 |  |
| `K3Atoms.DetTSystem.StokesB.s2_exact` | K3Atoms.DetStokesOffSlice | cf. `thm:det-stokes`, l. 8056; `rem:det-b-scope`, l. 9130 |  |
| `K3Atoms.DetTSystem.StokesB.sector_sub` | K3Atoms.DetStokesOffSlice | cf. `thm:det-stokes`, l. 8056; `rem:det-b-scope`, l. 9130 |  |
| `K3Atoms.DetTSystem.StokesB.theta_bounds` | K3Atoms.DetStokesOffSlice | cf. `thm:det-stokes`, l. 8056; `rem:det-b-scope`, l. 9130 |  |
| `K3Atoms.DetTSystem.StokesB.z0` | K3Atoms.DetStokesOffSlice | cf. `thm:det-stokes`, l. 8056; `rem:det-b-scope`, l. 9130 |  |
| `K3Atoms.DetTSystem.StokesB.z0_mul_conj_z2` | K3Atoms.DetStokesOffSlice | cf. `thm:det-stokes`, l. 8056; `rem:det-b-scope`, l. 9130 |  |
| `K3Atoms.DetTSystem.StokesB.z0_mul_z1` | K3Atoms.DetStokesOffSlice | cf. `thm:det-stokes`, l. 8056; `rem:det-b-scope`, l. 9130 |  |
| `K3Atoms.DetTSystem.StokesB.z0_mul_z2` | K3Atoms.DetStokesOffSlice | cf. `thm:det-stokes`, l. 8056; `rem:det-b-scope`, l. 9130 |  |
| `K3Atoms.DetTSystem.StokesB.z1` | K3Atoms.DetStokesOffSlice | cf. `thm:det-stokes`, l. 8056; `rem:det-b-scope`, l. 9130 |  |
| `K3Atoms.DetTSystem.StokesB.z1_sq` | K3Atoms.DetStokesOffSlice | cf. `thm:det-stokes`, l. 8056; `rem:det-b-scope`, l. 9130 |  |
| `K3Atoms.DetTSystem.StokesB.z2` | K3Atoms.DetStokesOffSlice | cf. `thm:det-stokes`, l. 8056; `rem:det-b-scope`, l. 9130 |  |
| `K3Atoms.DetTSystem.StokesB.z2coef` | K3Atoms.DetStokesOffSlice | cf. `thm:det-stokes`, l. 8056; `rem:det-b-scope`, l. 9130 |  |
| `K3Atoms.DetTSystem.StokesB.z2coef_eq` | K3Atoms.DetStokesOffSlice | cf. `thm:det-stokes`, l. 8056; `rem:det-b-scope`, l. 9130 |  |
| `K3Atoms.DetTSystem.dB_iotaB` | K3Atoms.DetStokesOffSlice | cf. `lem:det-reflection`, l. 5432; `rem:det-b-scope`, l. 9130 |  |
| `K3Atoms.DetTSystem.iotaB` | K3Atoms.DetStokesOffSlice | cf. `lem:det-reflection`, l. 5432; `rem:det-b-scope`, l. 9130 |  |
| `K3Atoms.DetTSystem.iotaB_iotaB` | K3Atoms.DetStokesOffSlice | cf. `lem:det-reflection`, l. 5432; `rem:det-b-scope`, l. 9130 |  |
| `K3Atoms.DetTSystem.iotaB_sig` | K3Atoms.DetStokesOffSlice | cf. `lem:det-reflection`, l. 5432; `rem:det-b-scope`, l. 9130 |  |
| `K3Atoms.DetTSystem.iotaB_sig_iotaB` | K3Atoms.DetStokesOffSlice | cf. `lem:det-reflection`, l. 5432; `rem:det-b-scope`, l. 9130 |  |
| `K3Atoms.DetTSystem.iotaB_sig_repB` | K3Atoms.DetStokesOffSlice | cf. `lem:det-reflection`, l. 5432; `rem:det-b-scope`, l. 9130 |  |
| `K3Atoms.DetTSystem.iotaB_sig_sq` | K3Atoms.DetStokesOffSlice | cf. `lem:det-reflection`, l. 5432; `rem:det-b-scope`, l. 9130 |  |
| `K3Atoms.DetTSystem.repB` | K3Atoms.DetStokesOffSlice | cf. `rem:det-b-scope`, l. 9130 |  |
| `K3Atoms.DetTSystem.repB_add_two_pi` | K3Atoms.DetStokesOffSlice | cf. `rem:det-b-scope`, l. 9130 |  |
| `K3Atoms.DetTSystem.repB_fixed_imag` | K3Atoms.DetStokesOffSlice | cf. `lem:det-reflection`, l. 5432; `cor:sr-median`, l. 8313 |  |
| `K3Atoms.DetTSystem.repB_fixed_real` | K3Atoms.DetStokesOffSlice | cf. `lem:det-reflection`, l. 5432; `rem:det-b-scope`, l. 9130 |  |
| `K3Atoms.DetTSystem.sig_three_iotaB_sig` | K3Atoms.DetStokesOffSlice | cf. `lem:det-reflection`, l. 5432; `rem:det-b-scope`, l. 9130 |  |
| `K3Atoms.DetTSystem.Reflection.dn_refl` | K3Atoms.DetTSystem | cf. `lem:det-reflection`, l. 5432 |  |
| `K3Atoms.DetTSystem.Reflection.dn_rot_real_on_ray` | K3Atoms.DetTSystem | cf. `lem:det-reflection`, l. 5432 |  |
| `K3Atoms.DetTSystem.SibuyaCauchy` | K3Atoms.DetTSystem | cf. `lem:det-tsystem`, l. 7579; `lem:det-reflection`, l. 5432 |  |
| `K3Atoms.DetTSystem.SibuyaCauchy.D` | K3Atoms.DetTSystem | cf. `lem:det-tsystem`, l. 7579 |  |
| `K3Atoms.DetTSystem.SibuyaCauchy.D_zero` | K3Atoms.DetTSystem | cf. `lem:det-tsystem`, l. 7579 |  |
| `K3Atoms.DetTSystem.SibuyaCauchy.const` | K3Atoms.DetTSystem | cf. `lem:det-tsystem`, l. 7579 |  |
| `K3Atoms.DetTSystem.SibuyaCauchy.const_dn` | K3Atoms.DetTSystem | cf. `lem:det-tsystem`, l. 7579 |  |
| `K3Atoms.DetTSystem.SibuyaCauchy.reflection` | K3Atoms.DetTSystem | cf. `lem:det-reflection`, l. 5432 |  |
| `K3Atoms.DetTSystem.SibuyaCauchy.tsystem` | K3Atoms.DetTSystem | cf. `lem:det-tsystem`, l. 7579 |  |
| `K3Atoms.DetTSystem.TSystem` | K3Atoms.DetTSystem | cf. `lem:det-tsystem`, l. 7579 |  |
| `K3Atoms.DetTSystem.Zm` | K3Atoms.DetTSystem | cf. `thm:det-twoterm`, l. 7622 |  |
| `K3Atoms.DetTSystem.Zp` | K3Atoms.DetTSystem | cf. `thm:det-twoterm`, l. 7622 |  |
| `K3Atoms.DetTSystem.adjW` | K3Atoms.DetTSystem | cf. `lem:det-tsystem`, l. 7579 |  |
| `K3Atoms.DetTSystem.conj_on_ray` | K3Atoms.DetTSystem | cf. `lem:det-reflection`, l. 5432 |  |
| `K3Atoms.DetTSystem.detW` | K3Atoms.DetTSystem | cf. `lem:det-tsystem`, l. 7579 |  |
| `K3Atoms.DetTSystem.detW_tsystem` | K3Atoms.DetTSystem | cf. `lem:det-tsystem`, l. 7579 |  |
| `K3Atoms.DetTSystem.dn` | K3Atoms.DetTSystem | cf. `lem:det-tsystem`, l. 7579 |  |
| `K3Atoms.DetTSystem.kappa0` | K3Atoms.DetTSystem | cf. `lem:det-tsystem`, l. 7579 |  |
| `K3Atoms.DetTSystem.normSq_dn_on_ray` | K3Atoms.DetTSystem | cf. `lem:det-tsystem`, l. 7579; `lem:det-reflection`, l. 5432 |  |
| `K3Atoms.DetTSystem.nu` | K3Atoms.DetTSystem | cf. `thm:det-twoterm`, l. 7622 |  |
| `K3Atoms.DetTSystem.re_Zm_on_ray` | K3Atoms.DetTSystem | cf. `thm:det-twoterm`, l. 7622 |  |
| `K3Atoms.DetTSystem.re_lateral_of_jump` | K3Atoms.DetTSystem | cf. `conj:jumps`, l. 6302 |  |
| `K3Atoms.DetTSystem.re_log_sub_on_ray` | K3Atoms.DetTSystem | cf. `lem:det-tsystem`, l. 7579; `lem:det-reflection`, l. 5432 |  |
| `K3Atoms.DetTSystem.re_log_sub_on_ray_exp` | K3Atoms.DetTSystem | cf. `lem:det-tsystem`, l. 7579; `lem:det-reflection`, l. 5432 |  |
| `K3Atoms.DetTSystem.sr_median_re` | K3Atoms.DetTSystem | cf. `lem:det-tsystem`, l. 7579; `lem:det-reflection`, l. 5432; `thm:det-twoterm`, l. 7622 |  |
| `K3Atoms.DetTSystem.tsystem_iff_dn` | K3Atoms.DetTSystem | cf. `lem:det-tsystem`, l. 7579 |  |
| `K3Atoms.DetTwoRay.threeArc_continuous_at_seams` | K3Atoms.DetTwoRay | cf. `eq:det-threearc`, l. 5476 |  |
| `K3Atoms.DetTwoRay.twoRayProduct_eq_mul` | K3Atoms.DetTwoRay | cf. `lem:det-tworay`, l. 5470; l. 5271 |  |
| `K3Atoms.DetTSystem.LGExt` | K3Atoms.DetTwoTerm | cf. `thm:det-twoterm`, l. 7622 |  |
| `K3Atoms.DetTSystem.LGExt.ne_zero` | K3Atoms.DetTwoTerm | cf. `thm:det-twoterm`, l. 7622 |  |
| `K3Atoms.DetTSystem.Zm_rot_one` | K3Atoms.DetTwoTerm | cf. `thm:det-twoterm`, l. 7622 |  |
| `K3Atoms.DetTSystem.Zm_rot_three` | K3Atoms.DetTwoTerm | cf. `thm:det-twoterm`, l. 7622 |  |
| `K3Atoms.DetTSystem.Zm_rot_two` | K3Atoms.DetTwoTerm | cf. `thm:det-twoterm`, l. 7622 |  |
| `K3Atoms.DetTSystem.abs_re_Zp_le_of_eq_zero` | K3Atoms.DetTwoTerm | cf. `cor:det-bs`, l. 7785 |  |
| `K3Atoms.DetTSystem.calZp` | K3Atoms.DetTwoTerm | cf. `cor:det-bs`, l. 7785 |  |
| `K3Atoms.DetTSystem.calZp_spec` | K3Atoms.DetTwoTerm | cf. `cor:det-bs`, l. 7785 |  |
| `K3Atoms.DetTSystem.cpow_rot` | K3Atoms.DetTwoTerm | cf. `thm:det-twoterm`, l. 7622 |  |
| `K3Atoms.DetTSystem.eq_zero_iff` | K3Atoms.DetTwoTerm | cf. `cor:det-bs`, l. 7785 |  |
| `K3Atoms.DetTSystem.eq_zero_iff_exp_eq_neg_one` | K3Atoms.DetTwoTerm | cf. `cor:det-bs`, l. 7785; `thm:det-twoterm`, l. 7622 |  |
| `K3Atoms.DetTSystem.exp_rot_nu` | K3Atoms.DetTwoTerm | cf. `thm:det-twoterm`, l. 7622 |  |
| `K3Atoms.DetTSystem.log_rot` | K3Atoms.DetTwoTerm | cf. `thm:det-twoterm`, l. 7622 |  |
| `K3Atoms.DetTSystem.threeterm` | K3Atoms.DetTwoTerm | cf. `thm:det-twoterm`, l. 7622; `lem:det-tsystem`, l. 7579 |  |
| `K3Atoms.DetTSystem.twoterm` | K3Atoms.DetTwoTerm | cf. `thm:det-twoterm`, l. 7622; `lem:det-tsystem`, l. 7579 |  |
| `K3Atoms.DetTSystem.twoterm_bounds` | K3Atoms.DetTwoTerm | cf. `thm:det-twoterm`, l. 7622 |  |
| `K3Atoms.DetTSystem.F3_Ahat_lt` | K3Atoms.DetTwoTermOffSlice | cf. `thm:det-twoterm`, l. 7622 |  |
| `K3Atoms.DetTSystem.LGRot` | K3Atoms.DetTwoTermOffSlice | cf. `thm:det-lg-b`, l. 9033; `thm:det-twoterm`, l. 7622 |  |
| `K3Atoms.DetTSystem.LGRot.F1` | K3Atoms.DetTwoTermOffSlice | cf. `thm:det-twoterm`, l. 7622 |  |
| `K3Atoms.DetTSystem.LGRot.F3` | K3Atoms.DetTwoTermOffSlice | cf. `thm:det-twoterm`, l. 7622 |  |
| `K3Atoms.DetTSystem.LGRot.F4` | K3Atoms.DetTwoTermOffSlice | cf. `thm:det-twoterm`, l. 7622 |  |
| `K3Atoms.DetTSystem.Qcub` | K3Atoms.DetTwoTermOffSlice | cf. `rem:det-b-scope`, l. 9130 |  |
| `K3Atoms.DetTSystem.Qcub_neg` | K3Atoms.DetTwoTermOffSlice | cf. `rem:det-b-scope`, l. 9130 |  |
| `K3Atoms.DetTSystem.Qcub_pullback` | K3Atoms.DetTwoTermOffSlice | cf. `rem:det-b-scope`, l. 9130 |  |
| `K3Atoms.DetTSystem.SibuyaCauchyB.crossRatio` | K3Atoms.DetTwoTermOffSlice | cf. `rem:det-b-scope`, l. 9130 |  |
| `K3Atoms.DetTSystem.SibuyaCauchyB.d` | K3Atoms.DetTwoTermOffSlice | cf. `rem:det-b-scope`, l. 9130 |  |
| `K3Atoms.DetTSystem.SibuyaCauchyB.d_add_five` | K3Atoms.DetTwoTermOffSlice | cf. `rem:det-b-scope`, l. 9130 |  |
| `K3Atoms.DetTSystem.SibuyaCauchyB.dn_tsystem` | K3Atoms.DetTwoTermOffSlice | cf. `rem:det-b-scope`, l. 9130; `thm:det-twoterm`, l. 7622 |  |
| `K3Atoms.DetTSystem.SibuyaCauchyB.dz` | K3Atoms.DetTwoTermOffSlice | cf. `rem:det-b-scope`, l. 9130 |  |
| `K3Atoms.DetTSystem.SibuyaCauchyB.dz_tsystem` | K3Atoms.DetTwoTermOffSlice | cf. `rem:det-b-scope`, l. 9130; `thm:det-twoterm`, l. 7622 |  |
| `K3Atoms.DetTSystem.SibuyaCauchyB.eq_zero_iff_F3` | K3Atoms.DetTwoTermOffSlice | cf. `thm:det-twoterm`, l. 7622; `cor:det-bs`, l. 7785 |  |
| `K3Atoms.DetTSystem.SibuyaCauchyB.eq_zero_iff_F3_log` | K3Atoms.DetTwoTermOffSlice | cf. `thm:det-twoterm`, l. 7622; `cor:det-bs`, l. 7785 | the single-strip asymptotics at the two rotated points are hypotheses. |
| `K3Atoms.DetTSystem.SibuyaCauchyB.rho_lt_one` | K3Atoms.DetTwoTermOffSlice | cf. `thm:det-twoterm`, l. 7622; `thm:det-lg-b`, l. 9033 |  |
| `K3Atoms.DetTSystem.SibuyaCauchyB.threeterm_F1` | K3Atoms.DetTwoTermOffSlice | cf. `thm:det-twoterm`, l. 7622; `thm:det-lg-b`, l. 9033 | the single-strip asymptotics at the two rotated points are hypotheses. |
| `K3Atoms.DetTSystem.SibuyaCauchyB.tsystem_sig` | K3Atoms.DetTwoTermOffSlice | cf. `rem:det-b-scope`, l. 9130 |  |
| `K3Atoms.DetTSystem.SibuyaCauchyB.twoterm_F3` | K3Atoms.DetTwoTermOffSlice | cf. `thm:det-twoterm`, l. 7622; `thm:det-lg-b`, l. 9033 | the single-strip asymptotics at the two rotated points are hypotheses. |
| `K3Atoms.DetTSystem.SibuyaCauchyB.twoterm_F4` | K3Atoms.DetTwoTermOffSlice | cf. `thm:det-twoterm`, l. 7622; `thm:det-lg-b`, l. 9033 | the single-strip asymptotics at the two rotated points are hypotheses. |
| `K3Atoms.DetTSystem.SibuyaCauchyB.twoterm_lead` | K3Atoms.DetTwoTermOffSlice | cf. `thm:det-twoterm`, l. 7622; `thm:det-lg-b`, l. 9033 | the leading-order asymptotics at the two rotated points are hypotheses. |
| `K3Atoms.DetTSystem.brk` | K3Atoms.DetTwoTermOffSlice | cf. `rem:det-b-scope`, l. 9130 |  |
| `K3Atoms.DetTSystem.brk_adj` | K3Atoms.DetTwoTermOffSlice | cf. `rem:det-b-scope`, l. 9130 |  |
| `K3Atoms.DetTSystem.brk_diag` | K3Atoms.DetTwoTermOffSlice | cf. `rem:det-b-scope`, l. 9130 |  |
| `K3Atoms.DetTSystem.brk_plucker` | K3Atoms.DetTwoTermOffSlice | cf. `rem:det-b-scope`, l. 9130; `lem:det-tsystem`, l. 7579 |  |
| `K3Atoms.DetTSystem.brk_zero_three` | K3Atoms.DetTwoTermOffSlice | cf. `rem:det-b-scope`, l. 9130 |  |
| `K3Atoms.DetTSystem.chamber_F1` | K3Atoms.DetTwoTermOffSlice | cf. `thm:det-twoterm`, l. 7622 |  |
| `K3Atoms.DetTSystem.chamber_F3` | K3Atoms.DetTwoTermOffSlice | cf. `thm:det-twoterm`, l. 7622 |  |
| `K3Atoms.DetTSystem.chamber_F4` | K3Atoms.DetTwoTermOffSlice | cf. `thm:det-twoterm`, l. 7622 |  |
| `K3Atoms.DetTSystem.chamber_reindex` | K3Atoms.DetTwoTermOffSlice | cf. `rem:det-b-scope`, l. 9130 |  |
| `K3Atoms.DetTSystem.chamber_zero_F1` | K3Atoms.DetTwoTermOffSlice | cf. `thm:det-twoterm`, l. 7622; `cor:det-bs`, l. 7785 |  |
| `K3Atoms.DetTSystem.chamber_zero_F3` | K3Atoms.DetTwoTermOffSlice | cf. `thm:det-twoterm`, l. 7622; `cor:det-bs`, l. 7785 |  |
| `K3Atoms.DetTSystem.circuit` | K3Atoms.DetTwoTermOffSlice | cf. `thm:det-twoterm`, l. 7622 | the symmetry of the companion paper (contour geometry) is a hypothesis. |
| `K3Atoms.DetTSystem.count_half` | K3Atoms.DetTwoTermOffSlice | cf. `cor:det-bs`, l. 7785 |  |
| `K3Atoms.DetTSystem.count_half_eq_round` | K3Atoms.DetTwoTermOffSlice | cf. `cor:det-bs`, l. 7785 |  |
| `K3Atoms.DetTSystem.cover` | K3Atoms.DetTwoTermOffSlice | cf. `thm:det-twoterm`, l. 7622 |  |
| `K3Atoms.DetTSystem.dB` | K3Atoms.DetTwoTermOffSlice | cf. `rem:det-b-scope`, l. 9130 |  |
| `K3Atoms.DetTSystem.dB_tsystem_of` | K3Atoms.DetTwoTermOffSlice | cf. `rem:det-b-scope`, l. 9130; `lem:det-tsystem`, l. 7579 |  |
| `K3Atoms.DetTSystem.edge_A` | K3Atoms.DetTwoTermOffSlice | cf. `thm:det-twoterm`, l. 7622 |  |
| `K3Atoms.DetTSystem.edge_B` | K3Atoms.DetTwoTermOffSlice | cf. `thm:det-twoterm`, l. 7622 |  |
| `K3Atoms.DetTSystem.edge_failure` | K3Atoms.DetTwoTermOffSlice | cf. `thm:det-twoterm`, l. 7622 | the convergence statements along the edge ray are hypotheses. |
| `K3Atoms.DetTSystem.exp_hbar_rot` | K3Atoms.DetTwoTermOffSlice | cf. `thm:det-twoterm`, l. 7622 |  |
| `K3Atoms.DetTSystem.exp_rot_nu_int` | K3Atoms.DetTwoTermOffSlice | cf. `thm:det-twoterm`, l. 7622 |  |
| `K3Atoms.DetTSystem.exp_two_pi_nu` | K3Atoms.DetTwoTermOffSlice | cf. `thm:det-twoterm`, l. 7622 |  |
| `K3Atoms.DetTSystem.exp_two_pi_nu_one` | K3Atoms.DetTwoTermOffSlice | cf. `thm:det-twoterm`, l. 7622 |  |
| `K3Atoms.DetTSystem.five_pi_div_two_lt` | K3Atoms.DetTwoTermOffSlice | cf. `thm:det-twoterm`, l. 7622 |  |
| `K3Atoms.DetTSystem.inside_F3` | K3Atoms.DetTwoTermOffSlice | cf. `thm:det-twoterm`, l. 7622 |  |
| `K3Atoms.DetTSystem.neg_omega_sq_mul_w` | K3Atoms.DetTwoTermOffSlice | cf. `rem:det-b-scope`, l. 9130 |  |
| `K3Atoms.DetTSystem.not_tendsto_one_add_of_norm` | K3Atoms.DetTwoTermOffSlice | cf. `thm:det-twoterm`, l. 7622 |  |
| `K3Atoms.DetTSystem.offset_even` | K3Atoms.DetTwoTermOffSlice | cf. `thm:det-twoterm`, l. 7622 |  |
| `K3Atoms.DetTSystem.offset_odd` | K3Atoms.DetTwoTermOffSlice | cf. `thm:det-twoterm`, l. 7622 | the identity `A₊(−ς) = A₋(ς) + 3π/2` (from the symmetry of the companion paper) is a hypothesis. |
| `K3Atoms.DetTSystem.sig_iterate` | K3Atoms.DetTwoTermOffSlice | cf. `rem:det-b-scope`, l. 9130 |  |
| `K3Atoms.DetTSystem.sign_odd_rep` | K3Atoms.DetTwoTermOffSlice | cf. `thm:det-twoterm`, l. 7622 |  |
| `K3Atoms.DetTSystem.slice_F1` | K3Atoms.DetTwoTermOffSlice | cf. `thm:det-twoterm`, l. 7622 |  |
| `K3Atoms.DetTSystem.slice_F3` | K3Atoms.DetTwoTermOffSlice | cf. `thm:det-twoterm`, l. 7622 |  |
| `K3Atoms.DetTSystem.slice_F4` | K3Atoms.DetTwoTermOffSlice | cf. `thm:det-twoterm`, l. 7622 |  |
| `K3Atoms.DetTSystem.slice_single` | K3Atoms.DetTwoTermOffSlice | cf. `thm:det-twoterm`, l. 7622 |  |
| `K3Atoms.DetTSystem.window_F1` | K3Atoms.DetTwoTermOffSlice | cf. `thm:det-twoterm`, l. 7622 |  |
| `K3Atoms.DetTSystem.window_F3` | K3Atoms.DetTwoTermOffSlice | cf. `thm:det-twoterm`, l. 7622 |  |
| `K3Atoms.DetTSystem.window_F4` | K3Atoms.DetTwoTermOffSlice | cf. `thm:det-twoterm`, l. 7622 |  |
| `K3Atoms.DetTSystem.ArgLog` | K3Atoms.DetWinding | cf. `cor:det-golden`, l. 5824 |  |
| `K3Atoms.DetTSystem.ArgLog.exists_int` | K3Atoms.DetWinding | cf. `cor:det-golden`, l. 5824 |  |
| `K3Atoms.DetTSystem.ArgLog.exists_of_ne_zero` | K3Atoms.DetWinding | cf. `cor:det-golden`, l. 5824 |  |
| `K3Atoms.DetTSystem.ArgLog.im_L_eq` | K3Atoms.DetWinding | cf. `cor:det-golden`, l. 5824 |  |
| `K3Atoms.DetTSystem.ArgLog.n_eq_zero` | K3Atoms.DetWinding | cf. `cor:det-golden`, l. 5824 |  |
| `K3Atoms.DetTSystem.ArgLog.n_eq_zero_certified` | K3Atoms.DetWinding | cf. `cor:det-golden`, l. 5824; `lem:det-lg-eff`, l. 9169 |  |
| `K3Atoms.DetTSystem.SibuyaCauchy.D_zero_eq_D00` | K3Atoms.DetWinding | cf. `eq:det-D0`, l. 5658 |  |
| `K3Atoms.DetTSystem.SibuyaCauchy.arg_D_zero` | K3Atoms.DetWinding | cf. `eq:det-D0`, l. 5658 |  |
| `K3Atoms.DetTSystem.SibuyaCauchy.im_D_zero` | K3Atoms.DetWinding | cf. `eq:det-D0`, l. 5658 |  |
| `K3Atoms.DetTSystem.SibuyaCauchy.logDeriv_zero_mem_line` | K3Atoms.DetWinding | cf. `lem:det-reflection`, l. 5432; `eq:det-zeta-real`, l. 5708 |  |
| `K3Atoms.DetTSystem.SibuyaCauchy.norm_D_zero` | K3Atoms.DetWinding | cf. `eq:det-D0`, l. 5658 |  |
| `K3Atoms.DetTSystem.exists_continuous_log` | K3Atoms.DetWinding | cf. `cor:det-golden`, l. 5824 |  |
| `K3Atoms.DetTSystem.five_Vbar_lt` | K3Atoms.DetWinding | cf. `cor:det-golden`, l. 5824; `lem:det-lg-eff`, l. 9169 |  |
| `K3Atoms.DetTSystem.n_eq_zero_of_ne_zero` | K3Atoms.DetWinding | cf. `cor:det-golden`, l. 5824; `lem:det-lg-eff`, l. 9169 |  |
| `K3Atoms.DetTSystem.pi_sub_gt` | K3Atoms.DetWinding | cf. `cor:det-golden`, l. 5824 |  |
| `K3Atoms.DetTSystem.rpow_twenty_gt` | K3Atoms.DetWinding | cf. `cor:det-golden`, l. 5824 |  |
| `K3Atoms.DetTSystem.zeta_one_mem_line` | K3Atoms.DetWinding | cf. `eq:det-zeta-real`, l. 5708 |  |
| `K3Atoms.DetZetaRes.zetaRes_golden` | K3Atoms.DetZetaRes | cf. `eq:det-zeta0`, l. 4994; `prop:det-log2`, l. 5791 | the decomposition of `ζ_D` and the continuation of `ζ_res` are hypotheses. |
| `K3Atoms.DetZetaRes.zetaRes_zero` | K3Atoms.DetZetaRes | cf. `eq:det-zeta0`, l. 4994; `prop:det-log2`, l. 5791 | the decomposition of `ζ_D` and the continuation of `ζ_res` are hypotheses. |
| `K3Atoms.DualSlicing.Slicing.dual_PI` | K3Atoms.DualSlicing | cf. l. 3692–3693 |  |
| `K3Atoms.DualSlicing.Slicing.dual_dual_P` | K3Atoms.DualSlicing | cf. l. 3673–3675 |  |
| `K3Atoms.DualSlicing.Slicing.dual_dual_Z` | K3Atoms.DualSlicing | cf. l. 3673–3675 |  |
| `K3Atoms.DualSlicing.toyDuality` | K3Atoms.DualSlicing | cf. `prop:dual-geometric`, l. 3651 |  |
| `K3Atoms.DualSlicing.toySlicing` | K3Atoms.DualSlicing | cf. `prop:dual-geometric`, l. 3651 |  |
| `K3Atoms.DualSlicing.toy_dual_geometric` | K3Atoms.DualSlicing | cf. `prop:dual-geometric`, l. 3651 |  |
| `K3Atoms.DualSlicing.toy_pt_stable` | K3Atoms.DualSlicing | cf. `prop:dual-geometric`, l. 3651 |  |
| `K3Atoms.ExtExceptional.extExceptional_all_windows_iff` | K3Atoms.ExtExceptional | cf. l. 1055–1060 |  |
| `K3Atoms.ExtExceptional.extExceptional_heartShift_iff` | K3Atoms.ExtExceptional | cf. l. 1055–1060 |  |
| `K3Atoms.GluedGeometric.toyTwoBlock` | K3Atoms.GluedGeometric | cf. `lem:glued-geometric`, l. 3905 |  |
| `K3Atoms.GluedGeometric.toy_glued_geometric` | K3Atoms.GluedGeometric | cf. `lem:glued-geometric`, l. 3905 |  |
| `K3Atoms.GluedGeometric.toy_hyp` | K3Atoms.GluedGeometric | cf. `lem:glued-geometric`, l. 3905 |  |
| `K3Atoms.Gluing.toyEntryGlue` | K3Atoms.Gluing | cf. `prop:entry-criterion`, l. 1343 |  |
| `K3Atoms.Gluing.toyEntry_criterion` | K3Atoms.Gluing | cf. `prop:entry-criterion`, l. 1343 |  |
| `K3Atoms.Gluing.toyEntry_not_orthHyp` | K3Atoms.Gluing | cf. `prop:entry-criterion`, l. 1343 |  |
| `K3Atoms.Gluing.toyEntry_path_orthHyp` | K3Atoms.Gluing | cf. `thm:entry`, l. 3326 |  |
| `K3Atoms.Gluing.toyHeart` | K3Atoms.Gluing | cf. `lem:orth`, l. 1288 |  |
| `K3Atoms.Gluing.toyHeartExt` | K3Atoms.Gluing | cf. `prop:entry-criterion`, l. 1343 |  |
| `K3Atoms.Gluing.toyHeartProj` | K3Atoms.Gluing | cf. l. 3543–3545 |  |
| `K3Atoms.Gluing.toySerreRotation` | K3Atoms.Gluing | cf. `lem:serre-rotation`, l. 3622 |  |
| `K3Atoms.HWKB.HypWKB` | K3Atoms.HWKB | cf. `thm:det-lg`, l. 6978; l. 7246–7248 | a hypothesis structure, with `\|W[ψ₋, ψ₊]\| = 2` built in; v3 proves its content (Theorem `thm:det-lg`(ii), with `W = 2e^{iπ/10}`), not formalized here. |
| `K3Atoms.HWKB.WKBLead` | K3Atoms.HWKB | cf. `thm:det-lg`, l. 6978; `prop:det-log2`, l. 5791 | taken as a hypothesis; v3 proves it (Theorem `thm:det-lg`(i), on `\|arg a\| < 2π/5`), and its proof of Prop. `prop:det-log2` uses only this leading-order form (Lemma `lem:det-mellin` with `N = 1`). `WKBLead.ofLG` (`K3Atoms.DetLG`) derives it. |
| `K3Atoms.HWKB.HypWKB.exp_w_eq` | K3Atoms.HWKBConsequences | cf. l. 7130–7132 |  |
| `K3Atoms.HWKB.HypWKB.wronskian_eq` | K3Atoms.HWKBConsequences | cf. l. 7130–7132 |  |
| `K3Atoms.HWKB.WKBLead.exp_w_eq` | K3Atoms.HWKBConsequences | cf. l. 7130–7132 |  |
| `K3Atoms.HWKB.WKBLead.wronskian_eq` | K3Atoms.HWKBConsequences | cf. l. 7130–7132 |  |
| `K3Atoms.HWKB.WKBData` | K3Atoms.HWKBVoros | cf. `thm:det-lg`, l. 6978; l. 7246–7248 | as for `HypWKB` (a hypothesis structure; v3 proves its content, Theorem `thm:det-lg`(ii)). |
| `K3Atoms.KrzSelection.Gx_checks` | K3Atoms.KrzSelection | cf. l. 3594–3601 |  |
| `K3Atoms.KrzSelection.Kx_checks` | K3Atoms.KrzSelection | cf. l. 3594–3601 |  |
| `K3Atoms.KrzSelection.chi_O_table` | K3Atoms.KrzSelection | cf. l. 3554–3557 |  |
| `K3Atoms.KrzSelection.gram_Ku` | K3Atoms.KrzSelection | cf. l. 2875–2879 |  |
| `K3Atoms.KrzSelection.kb_mem` | K3Atoms.KrzSelection | cf. l. 2875–2879 |  |
| `K3Atoms.KrzSelection.ku_amb_eq` | K3Atoms.KrzSelection | cf. l. 2875–2879 |  |
| `K3Atoms.KrzSelection.toddY` | K3Atoms.KrzSelection | cf. l. 3554–3557 |  |
| `K3Atoms.KrzSelection.todd_Y_spec` | K3Atoms.KrzSelection | cf. l. 3554–3557 |  |
| `K3Atoms.KrzSelection.toy` | K3Atoms.KrzSelection | cf. `prop:krz-selection`, l. 3500 |  |
| `K3Atoms.KrzSelection.toy1_kuzGlued` | K3Atoms.KrzSelection | cf. `prop:krz-selection`, l. 3500 |  |
| `K3Atoms.KrzSelection.toy4` | K3Atoms.KrzSelection | cf. `prop:krz-selection`, l. 3500 |  |
| `K3Atoms.KrzSelection.toy4_hyps` | K3Atoms.KrzSelection | cf. `prop:krz-selection`, l. 3500 |  |
| `K3Atoms.KrzSelection.toy4_krz_selection` | K3Atoms.KrzSelection | cf. `prop:krz-selection`, l. 3500 |  |
| `K3Atoms.KunnethTables.collection_K0_basis` | K3Atoms.KunnethTables | cf. `lem:ext`, l. 1763 | K-theoretic consequence only: fullness (the four objects generate `D^b(ℙ¹ × ℙ¹)` as a triangulated category) is not formalised; `K₀(ℙ¹ × ℙ¹) ≅ ℤ⁴` via these coordinates is the classical input of `P1Classes`. |
| `K3Atoms.KuzA2Lattice.Psi_cube` | K3Atoms.KuzA2Lattice | cf. `rem:coupled-preview`, l. 2315 |  |
| `K3Atoms.KuzA2Lattice.Psi_eq_refl1_refl2` | K3Atoms.KuzA2Lattice | cf. `rem:coupled-preview`, l. 2315 |  |
| `K3Atoms.KuzA2Lattice.Psi_ne_id` | K3Atoms.KuzA2Lattice | cf. `rem:coupled-preview`, l. 2315 |  |
| `K3Atoms.KuzA2Lattice.chi_Psi` | K3Atoms.KuzA2Lattice | cf. `rem:coupled-preview`, l. 2315 |  |
| `K3Atoms.KuzA2Lattice.chi_self_le` | K3Atoms.KuzA2Lattice | cf. `rem:coupled-preview`, l. 2315 |  |
| `K3Atoms.KuzA2Lattice.chi_self_ne_two` | K3Atoms.KuzA2Lattice | cf. `rem:coupled-preview`, l. 2315 |  |
| `K3Atoms.KuzA2Lattice.chi_skew` | K3Atoms.KuzA2Lattice | cf. `rem:coupled-preview`, l. 2315 |  |
| `K3Atoms.KuzA2Lattice.chi_symm` | K3Atoms.KuzA2Lattice | cf. `rem:coupled-preview`, l. 2315 |  |
| `K3Atoms.KuzA2Lattice.mob_fixed_iff` | K3Atoms.KuzA2Lattice | cf. `rem:coupled-preview`, l. 2315 |  |
| `K3Atoms.KuzA2Lattice.mob_fixed_im_pos_iff` | K3Atoms.KuzA2Lattice | cf. `rem:coupled-preview`, l. 2315 |  |
| `K3Atoms.KuzA2Lattice.no_walls` | K3Atoms.KuzA2Lattice | cf. `rem:coupled-preview`, l. 2315 |  |
| `K3Atoms.KuzA2Lattice.no_walls_blms` | K3Atoms.KuzA2Lattice | cf. `rem:coupled-preview`, l. 2315; l. 2898–2904 |  |
| `K3Atoms.KuzA2Lattice.no_walls_of_zeta3` | K3Atoms.KuzA2Lattice | cf. `rem:coupled-preview`, l. 2315 |  |
| `K3Atoms.KuzA2Lattice.ratio_comp_Psi` | K3Atoms.KuzA2Lattice | cf. `rem:coupled-preview`, l. 2315 |  |
| `K3Atoms.KuzA2Lattice.sq_add_add_one_eq_zero_iff` | K3Atoms.KuzA2Lattice | cf. `rem:coupled-preview`, l. 2315 |  |
| `K3Atoms.LegendreComplex.F` | K3Atoms.LegendreComplex | cf. `eq:app-symp`, l. 6849 |  |
| `K3Atoms.LegendreComplex.G` | K3Atoms.LegendreComplex | cf. `eq:app-symp`, l. 6849 |  |
| `K3Atoms.LegendreComplex.Lfun_eq_two` | K3Atoms.LegendreComplex | cf. `eq:app-symp`, l. 6849 |  |
| `K3Atoms.LegendreComplex.Lfun_two` | K3Atoms.LegendreComplex | cf. `eq:app-symp`, l. 6849 |  |
| `K3Atoms.LegendreComplex.PairCycle` | K3Atoms.LegendreComplex | cf. l. 6844–6848 |  |
| `K3Atoms.LegendreComplex.PairCycle.branch` | K3Atoms.LegendreComplex | cf. l. 6844–6848 |  |
| `K3Atoms.LegendreComplex.PairCycle.circle` | K3Atoms.LegendreComplex | cf. l. 6844–6848 |  |
| `K3Atoms.LegendreComplex.PairCycle.perA_eq` | K3Atoms.LegendreComplex | cf. l. 6844–6848 |  |
| `K3Atoms.LegendreComplex.PairCycle.perB_eq` | K3Atoms.LegendreComplex | cf. l. 6844–6848 |  |
| `K3Atoms.LegendreComplex.combination_eq_Lfun` | K3Atoms.LegendreComplex | cf. `eq:app-symp`, l. 6849 |  |
| `K3Atoms.LegendreComplex.cubic_roots` | K3Atoms.LegendreComplex | cf. l. 6844–6848 |  |
| `K3Atoms.LegendreComplex.domain` | K3Atoms.LegendreComplex | cf. `eq:app-symp`, l. 6849 |  |
| `K3Atoms.LegendreComplex.exists_labelling` | K3Atoms.LegendreComplex | cf. `eq:app-symp`, l. 6849 |  |
| `K3Atoms.LegendreComplex.hasDerivAt_Lfun` | K3Atoms.LegendreComplex | cf. `eq:app-symp`, l. 6849 |  |
| `K3Atoms.LegendreComplex.pairA` | K3Atoms.LegendreComplex | cf. l. 6844–6848 |  |
| `K3Atoms.LegendreComplex.pairB` | K3Atoms.LegendreComplex | cf. l. 6844–6848 |  |
| `K3Atoms.LegendreComplex.pf_F` | K3Atoms.LegendreComplex | cf. `eq:app-symp`, l. 6849 |  |
| `K3Atoms.LegendreComplex.pf_G` | K3Atoms.LegendreComplex | cf. `eq:app-symp`, l. 6849 |  |
| `K3Atoms.LegendreComplex.PairCycle.eval_endpoints` | K3Atoms.LegendreMonodromy | cf. l. 6844–6848 |  |
| `K3Atoms.LegendreComplex.PairCycle.one_lt_norm_of_root` | K3Atoms.LegendreMonodromy | cf. l. 6844–6848 |  |
| `K3Atoms.LegendreComplex.PairCycle.periods` | K3Atoms.LegendreMonodromy | cf. l. 6844–6848 |  |
| `K3Atoms.LegendreComplex.PairCycle.periods_eq_or_neg` | K3Atoms.LegendreMonodromy | cf. l. 6844–6848 |  |
| `K3Atoms.LegendreMonodromy.F_neg` | K3Atoms.LegendreMonodromy | cf. l. 6844–6848 |  |
| `K3Atoms.LegendreMonodromy.G_neg` | K3Atoms.LegendreMonodromy | cf. l. 6844–6848 |  |
| `K3Atoms.LegendreMonodromy.IsPeriodBasis` | K3Atoms.LegendreMonodromy | cf. `eq:app-symp`, l. 6849 |  |
| `K3Atoms.LegendreMonodromy.IsPeriodBasis.exists_eq_basisAct` | K3Atoms.LegendreMonodromy | cf. `eq:app-symp`, l. 6849 |  |
| `K3Atoms.LegendreMonodromy.IsPeriodBasis.legendreForm_eq` | K3Atoms.LegendreMonodromy | cf. `eq:app-symp`, l. 6849 |  |
| `K3Atoms.LegendreMonodromy.basisAct` | K3Atoms.LegendreMonodromy | cf. `eq:app-symp`, l. 6849 |  |
| `K3Atoms.LegendreMonodromy.continuousAt_basisFormula` | K3Atoms.LegendreMonodromy | cf. l. 6844–6848 |  |
| `K3Atoms.LegendreMonodromy.example_loop` | K3Atoms.LegendreMonodromy | cf. `eq:app-symp`, l. 6849 |  |
| `K3Atoms.LegendreMonodromy.exists_SL2_of_int` | K3Atoms.LegendreMonodromy | cf. `eq:app-symp`, l. 6849 |  |
| `K3Atoms.LegendreMonodromy.exists_SL2_of_legendreForm` | K3Atoms.LegendreMonodromy | cf. `eq:app-symp`, l. 6849 |  |
| `K3Atoms.LegendreMonodromy.exists_isPeriodBasis` | K3Atoms.LegendreMonodromy | cf. `eq:app-symp`, l. 6849 |  |
| `K3Atoms.LegendreMonodromy.exists_perm_mem_domain` | K3Atoms.LegendreMonodromy | cf. `eq:app-symp`, l. 6849 |  |
| `K3Atoms.LegendreMonodromy.exists_roots_of_pairCycle` | K3Atoms.LegendreMonodromy | cf. l. 6844–6848 |  |
| `K3Atoms.LegendreMonodromy.isPeriodBasis_pair` | K3Atoms.LegendreMonodromy | cf. `eq:app-symp`, l. 6849 |  |
| `K3Atoms.LegendreMonodromy.legendreForm` | K3Atoms.LegendreMonodromy | cf. `eq:app-symp`, l. 6849 |  |
| `K3Atoms.LegendreMonodromy.legendreForm_adjacent` | K3Atoms.LegendreMonodromy | cf. `eq:app-symp`, l. 6849 |  |
| `K3Atoms.LegendreMonodromy.legendreForm_basisAct` | K3Atoms.LegendreMonodromy | cf. `eq:app-symp`, l. 6849 |  |
| `K3Atoms.LegendreMonodromy.legendreForm_trichotomy` | K3Atoms.LegendreMonodromy | cf. `eq:app-symp`, l. 6849 |  |
| `K3Atoms.LegendreMonodromy.relabel_SL2` | K3Atoms.LegendreMonodromy | cf. `eq:app-symp`, l. 6849; l. 6873–6875 | At the level of periods of the explicit circles (not of homology classes); the matrix entries are `0, ±1` (Legendre combinations divided by `−8πi`). |
| `K3Atoms.LegendreMonodromy.transport` | K3Atoms.LegendreMonodromy | cf. `eq:app-symp`, l. 6849; l. 6844–6848 | Periods of explicit circles (not homology classes); the path of roots is an input (no lifting of paths in `(a, b)`-space); uniqueness of the transported basis is not stated. |
| `K3Atoms.LegendreMonodromy.transport_cubic` | K3Atoms.LegendreMonodromy | cf. `eq:app-symp`, l. 6849; l. 6844–6848 | The continuous root labelling is a hypothesis (lifting a path in `{Δ ≠ 0}` to the roots is not formalised); periods of explicit circles, not homology classes. |
| `K3Atoms.LegendrePeriods.legendre_real_periods` | K3Atoms.LegendrePeriods | cf. `eq:app-symp`, l. 6849; l. 6883–6886 |  |
| `K3Atoms.LevinAbel.log_norm_rayProduct_eq_integral` | K3Atoms.LevinAbel | cf. `lem:det-tworay`, l. 5470; l. 5493–5499 |  |
| `K3Atoms.LevinAbel.log_norm_rayProduct_eq_tsum` | K3Atoms.LevinAbel | cf. `lem:det-tworay`, l. 5470; l. 5493–5499 |  |
| `K3Atoms.DetTwoRay.RegularDensity.of_density` | K3Atoms.LevinDensity | cf. `lem:det-tworay`, l. 5470 |  |
| `K3Atoms.DetTwoRay.RegularDensity.of_tendsto_div` | K3Atoms.LevinDensity | cf. `lem:det-tworay`, l. 5470; `app:det`, l. 6709 |  |
| `K3Atoms.DetTwoRay.tendsto_of_density` | K3Atoms.LevinDensity | cf. `lem:det-tworay`, l. 5470 |  |
| `K3Atoms.DetTwoRay.RegularDensity.summable_inv_sq` | K3Atoms.LevinGrowth | cf. `lem:det-tworay`, l. 5470 |  |
| `K3Atoms.DetTwoRay.differentiable_rayProduct` | K3Atoms.LevinGrowth | cf. `lem:det-tworay`, l. 5470 |  |
| `K3Atoms.DetTwoRay.isCRG_const` | K3Atoms.LevinGrowth | cf. `lem:det-tworay`, l. 5470 |  |
| `K3Atoms.DetTwoRay.isCRG_one` | K3Atoms.LevinGrowth | cf. `lem:det-tworay`, l. 5470 |  |
| `K3Atoms.DetTwoRay.rayIndicator_eq_mul_integral` | K3Atoms.LevinGrowth | cf. `lem:det-tworay`, l. 5470; l. 5493–5501 |  |
| `K3Atoms.LevinIntegrals.integral_log_norm_weierstrassFactor_one_mul_rpow` | K3Atoms.LevinIntegrals | cf. `lem:det-tworay`, l. 5470; l. 5493–5501 |  |
| `K3Atoms.LevinSingleRay.indicator_rayProduct` | K3Atoms.LevinSingleRay | cf. `lem:det-tworay`, l. 5470; l. 5493–5499 |  |
| `K3Atoms.LevinSingleRay.tendstoUniformlyOn_log_norm_rayProduct` | K3Atoms.LevinSingleRay | cf. `lem:det-tworay`, l. 5470; l. 5493–5499 |  |
| `K3Atoms.LevinSingleRay.tendsto_log_norm_rayProduct` | K3Atoms.LevinSingleRay | cf. `lem:det-tworay`, l. 5470; l. 5493–5499 |  |
| `K3Atoms.LoopPeriods.LiftedLoop` | K3Atoms.LoopPeriods | cf. `eq:app-symp`, l. 6849 |  |
| `K3Atoms.LoopPeriods.LiftedLoop.exists_int_period` | K3Atoms.LoopPeriods | cf. `eq:app-symp`, l. 6849 |  |
| `K3Atoms.LoopPeriods.LiftedLoop.exists_int_periodVector` | K3Atoms.LoopPeriods | cf. `eq:app-symp`, l. 6849 |  |
| `K3Atoms.LoopPeriods.LiftedLoop.period_eq_sum_jump` | K3Atoms.LoopPeriods | cf. `eq:app-symp`, l. 6849 |  |
| `K3Atoms.LoopPeriods.LiftedPiece` | K3Atoms.LoopPeriods | cf. `eq:app-symp`, l. 6849 |  |
| `K3Atoms.LoopPeriods.LiftedPiece.CrossesOnce` | K3Atoms.LoopPeriods | cf. `eq:app-symp`, l. 6849 |  |
| `K3Atoms.LoopPeriods.LiftedPiece.period_eq` | K3Atoms.LoopPeriods | cf. `eq:app-symp`, l. 6849 |  |
| `K3Atoms.LoopPeriods.LiftedPiece.period_eq_of_crosses` | K3Atoms.LoopPeriods | cf. `eq:app-symp`, l. 6849 |  |
| `K3Atoms.LoopPeriods.example_liftedLoopIn` | K3Atoms.LoopPeriodsBasis | cf. `eq:app-symp`, l. 6849 |  |
| `K3Atoms.LoopPeriods.exists_dir_periodVector` | K3Atoms.LoopPeriodsBasis | cf. `eq:app-symp`, l. 6849 |  |
| `K3Atoms.LoopPeriods.exists_goodDir` | K3Atoms.LoopPeriodsBasis | cf. `eq:app-symp`, l. 6849 |  |
| `K3Atoms.LoopPeriods.exists_liftedLoopIn_crossing` | K3Atoms.LoopPeriodsBasis | cf. `eq:app-symp`, l. 6849 |  |
| `K3Atoms.LoopPeriods.exists_unit_im_nonpos` | K3Atoms.LoopPeriodsBasis | cf. `eq:app-symp`, l. 6849 |  |
| `K3Atoms.LoopPeriods.mem_span_of_shared` | K3Atoms.LoopPeriodsBasis | cf. `eq:app-symp`, l. 6849 |  |
| `K3Atoms.LoopPeriods.Fprim` | K3Atoms.LoopPeriodsBranch | cf. `eq:app-symp`, l. 6849 |  |
| `K3Atoms.LoopPeriods.Fprim_add_Gprim_right` | K3Atoms.LoopPeriodsBranch | cf. `eq:app-symp`, l. 6849 |  |
| `K3Atoms.LoopPeriods.Fprim_sub_Gprim_left` | K3Atoms.LoopPeriodsBranch | cf. `eq:app-symp`, l. 6849 |  |
| `K3Atoms.LoopPeriods.Gprim` | K3Atoms.LoopPeriodsBranch | cf. `eq:app-symp`, l. 6849 |  |
| `K3Atoms.LoopPeriods.cutPlane` | K3Atoms.LoopPeriodsBranch | cf. `eq:app-symp`, l. 6849 |  |
| `K3Atoms.LoopPeriods.hasDerivAt_Fprim` | K3Atoms.LoopPeriodsBranch | cf. `eq:app-symp`, l. 6849 |  |
| `K3Atoms.LoopPeriods.hasDerivAt_Gprim` | K3Atoms.LoopPeriodsBranch | cf. `eq:app-symp`, l. 6849 |  |
| `K3Atoms.LoopPeriods.jump` | K3Atoms.LoopPeriodsBranch | cf. `eq:app-symp`, l. 6849 |  |
| `K3Atoms.LoopPeriods.stripV` | K3Atoms.LoopPeriodsBranch | cf. `eq:app-symp`, l. 6849 |  |
| `K3Atoms.LoopPeriods.yAlt` | K3Atoms.LoopPeriodsBranch | cf. `eq:app-symp`, l. 6849 |  |
| `K3Atoms.LoopPeriods.yAlt_eq_left` | K3Atoms.LoopPeriodsBranch | cf. `eq:app-symp`, l. 6849 |  |
| `K3Atoms.LoopPeriods.yAlt_eq_right` | K3Atoms.LoopPeriodsBranch | cf. `eq:app-symp`, l. 6849 |  |
| `K3Atoms.LoopPeriods.yU` | K3Atoms.LoopPeriodsBranch | cf. `eq:app-symp`, l. 6849 |  |
| `K3Atoms.LoopPeriods.yU_sq` | K3Atoms.LoopPeriodsBranch | cf. `eq:app-symp`, l. 6849 |  |
| `K3Atoms.LoopPeriods.GoodDir` | K3Atoms.LoopPeriodsCircle | cf. `eq:app-symp`, l. 6849 |  |
| `K3Atoms.LoopPeriods.crossesOnce_arc` | K3Atoms.LoopPeriodsCircle | cf. `eq:app-symp`, l. 6849 |  |
| `K3Atoms.LoopPeriods.curvePiece` | K3Atoms.LoopPeriodsCircle | cf. `eq:app-symp`, l. 6849 |  |
| `K3Atoms.LoopPeriods.exists_two_arcs` | K3Atoms.LoopPeriodsCircle | cf. `eq:app-symp`, l. 6849 |  |
| `K3Atoms.LoopPeriods.pairCycle_liftedLoopIn` | K3Atoms.LoopPeriodsCircle | cf. `eq:app-symp`, l. 6849 |  |
| `K3Atoms.LoopPeriods.pairCycle_period_eq` | K3Atoms.LoopPeriodsCircle | cf. `eq:app-symp`, l. 6849 |  |
| `K3Atoms.LoopPeriods.WedgeStar` | K3Atoms.LoopPeriodsPrimitive | cf. `eq:app-symp`, l. 6849 |  |
| `K3Atoms.LoopPeriods.hasDerivAt_wedgeIntegral_of_wedgeStar` | K3Atoms.LoopPeriodsPrimitive | cf. `eq:app-symp`, l. 6849 |  |
| `K3Atoms.LoopPeriods.wedgeStar_down` | K3Atoms.LoopPeriodsPrimitive | cf. `eq:app-symp`, l. 6849 |  |
| `K3Atoms.LoopPeriods.wedgeStar_strip` | K3Atoms.LoopPeriodsPrimitive | cf. `eq:app-symp`, l. 6849 |  |
| `K3Atoms.LoopPeriods.wedgeStar_up` | K3Atoms.LoopPeriodsPrimitive | cf. `eq:app-symp`, l. 6849 |  |
| `K3Atoms.LoopPeriods.LiftedLoopIn` | K3Atoms.LoopPeriodsRotation | cf. `eq:app-symp`, l. 6849 |  |
| `K3Atoms.LoopPeriods.LiftedLoopIn.exists_int_period` | K3Atoms.LoopPeriodsRotation | cf. `eq:app-symp`, l. 6849 |  |
| `K3Atoms.LoopPeriods.LiftedPiece.period_rot` | K3Atoms.LoopPeriodsRotation | cf. `eq:app-symp`, l. 6849 |  |
| `K3Atoms.LoopPeriods.LiftedPiece.rot` | K3Atoms.LoopPeriodsRotation | cf. `eq:app-symp`, l. 6849 |  |
| `K3Atoms.LoopPeriods.jumpIn` | K3Atoms.LoopPeriodsRotation | cf. `eq:app-symp`, l. 6849 |  |
| `K3Atoms.LoopPeriods.period_two_crossings` | K3Atoms.LoopPeriodsRotation | cf. `eq:app-symp`, l. 6849 |  |
| `K3Atoms.BetaMellin.betaIntegral_mul_betaIntegral_half` | K3Atoms.Mathlib.BetaMellin | cf. l. 6883–6884 |  |
| `K3Atoms.BetaMellin.integral_cpow_mul_one_sub_rpow` | K3Atoms.Mathlib.BetaMellin | cf. l. 6876–6879 |  |
| `K3Atoms.CircleReflect.integral_comp_neg` | K3Atoms.Mathlib.CircleReflect | cf. `eq:app-symp`, l. 6849 |  |
| `K3Atoms.CircleReflect.integral_comp_reflect` | K3Atoms.Mathlib.CircleReflect | cf. `eq:app-symp`, l. 6849 |  |
| `K3Atoms.CircleReflect.integral_neg` | K3Atoms.Mathlib.CircleReflect | cf. `eq:app-symp`, l. 6849 |  |
| `K3Atoms.EllipticLegendre.legendre_relation` | K3Atoms.Mathlib.EllipticLegendre | cf. l. 6036–6039; l. 6883–6886 |  |
| `K3Atoms.PathTransport.exists_continuous_pow_eq` | K3Atoms.Mathlib.PathTransport | cf. `eq:app-symp`, l. 6849 |  |
| `K3Atoms.PathTransport.exists_continuous_section` | K3Atoms.Mathlib.PathTransport | cf. `eq:app-symp`, l. 6849 |  |
| `K3Atoms.NaturalSOD.betti` | K3Atoms.NaturalSOD | cf. l. 2347–2354 |  |
| `K3Atoms.NaturalSOD.FourfoldData.model` | K3Atoms.NaturalSODModel | cf. `prop:natural-sod`, l. 2624 | `gch` is `ch` without the Gamma class, and `Ku` is the numerical lattice `⟨O, O(1), O(2)⟩^⊥`; objects are classes, not complexes. |
| `K3Atoms.NaturalSOD.Model.Gen` | K3Atoms.NaturalSODModel | cf. `prop:natural-sod`, l. 2624 |  |
| `K3Atoms.NaturalSOD.Model.ch` | K3Atoms.NaturalSODModel | cf. `prop:natural-sod`, l. 2624 |  |
| `K3Atoms.NaturalSOD.Model.ch_lam1` | K3Atoms.NaturalSODModel | cf. `prop:natural-sod`, l. 2624 |  |
| `K3Atoms.NaturalSOD.Model.ch_lam2` | K3Atoms.NaturalSODModel | cf. `prop:natural-sod`, l. 2624 |  |
| `K3Atoms.NaturalSOD.Model.chiB` | K3Atoms.NaturalSODModel | cf. `prop:natural-sod`, l. 2624 |  |
| `K3Atoms.NaturalSOD.Model.chiGen` | K3Atoms.NaturalSODModel | cf. `prop:natural-sod`, l. 2624 |  |
| `K3Atoms.NaturalSOD.Model.chiGen_cast` | K3Atoms.NaturalSODModel | cf. `prop:natural-sod`, l. 2624 |  |
| `K3Atoms.NaturalSOD.Model.chi_cast` | K3Atoms.NaturalSODModel | cf. `prop:natural-sod`, l. 2624 |  |
| `K3Atoms.NaturalSOD.Model.ku_lam1` | K3Atoms.NaturalSODModel | cf. `prop:natural-sod`, l. 2624 |  |
| `K3Atoms.NaturalSOD.Model.ku_lam2` | K3Atoms.NaturalSODModel | cf. `prop:natural-sod`, l. 2624 |  |
| `K3Atoms.NaturalSOD.Model.pairC` | K3Atoms.NaturalSODModel | cf. `prop:natural-sod`, l. 2624 |  |
| `K3Atoms.NaturalSOD.canonicalSectors` | K3Atoms.NaturalSODModel | cf. `prop:natural-sod`, l. 2624 |  |
| `K3Atoms.NaturalSOD.chi4_expand` | K3Atoms.NaturalSODModel | cf. `prop:natural-sod`, l. 2624 |  |
| `K3Atoms.NaturalSOD.natural_sod_two_consistent` | K3Atoms.NaturalSODModel | cf. `prop:natural-sod`, l. 2624 |  |
| `K3Atoms.NaturalSOD.secA` | K3Atoms.NaturalSODModel | cf. `prop:natural-sod`, l. 2624 |  |
| `K3Atoms.NaturalTail.eq_of_int_valued` | K3Atoms.NaturalTail | cf. `prop:natural-tail`, l. 3183 |  |
| `K3Atoms.Pentagon.pentagon_fails_reversed` | K3Atoms.Pentagon | cf. `eq:pentagon`, l. 4287 |  |
| `K3Atoms.Pentagon.pentagon_fails_untwisted` | K3Atoms.Pentagon | cf. `eq:pentagon`, l. 4287 |  |
| `K3Atoms.RealPeriods.CycleData.circle_collapse` | K3Atoms.PeriodLink | cf. l. 4740–4746 |  |
| `K3Atoms.PhaseAlignment.aligned_not_even_example` | K3Atoms.PhaseAlignment | cf. l. 1194–1198 |  |
| `K3Atoms.PhaseAlignment.flicker_next` | K3Atoms.PhaseAlignment | cf. l. 6701–6706 |  |
| `K3Atoms.ProdResonance.example_resonance` | K3Atoms.ProdResonance | cf. `prop:prod-entry`, l. 2047 |  |
| `K3Atoms.QcPerturb.Gluing.HLJRPath.toQcPerturbData` | K3Atoms.QcPerturb | cf. `lem:qc-perturb`, l. 3144 |  |
| `K3Atoms.QuantumPeriodsHigher.Z10_slice_certificate` | K3Atoms.QuantumPeriodsHigher | cf. l. 5280–5285 |  |
| `K3Atoms.QuantumPeriodsHigher.Z10_slice_period` | K3Atoms.QuantumPeriodsHigher | cf. l. 5280–5285 |  |
| `K3Atoms.QuantumPeriodsHigher.Z12_slice_certificate` | K3Atoms.QuantumPeriodsHigher | cf. l. 5280–5285 |  |
| `K3Atoms.QuantumPeriodsHigher.Z12_slice_period` | K3Atoms.QuantumPeriodsHigher | cf. l. 5280–5285 |  |
| `K3Atoms.QuantumPeriodsHigher.Z14_slice_certificate` | K3Atoms.QuantumPeriodsHigher | cf. l. 5280–5285 |  |
| `K3Atoms.QuantumPeriodsHigher.Z14_slice_period` | K3Atoms.QuantumPeriodsHigher | cf. l. 5280–5285 |  |
| `K3Atoms.QuantumPeriodsHigher.Z16_slice_certificate` | K3Atoms.QuantumPeriodsHigher | cf. l. 5176–5179; l. 5280–5285 |  |
| `K3Atoms.QuantumPeriodsHigher.Z16_slice_period` | K3Atoms.QuantumPeriodsHigher | cf. l. 5176–5179; l. 5280–5285 |  |
| `K3Atoms.QuasiConvergence.Profile` | K3Atoms.QuasiConvergence | cf. `lem:qc-perturb`, l. 3144 |  |
| `K3Atoms.QuasiConvergence.Profile.Close.refl` | K3Atoms.QuasiConvergence | cf. `lem:qc-perturb`, l. 3144 |  |
| `K3Atoms.QuasiConvergence.Profile.Close.symm` | K3Atoms.QuasiConvergence | cf. `lem:qc-perturb`, l. 3144 |  |
| `K3Atoms.QuasiConvergence.Profile.Close.trans` | K3Atoms.QuasiConvergence | cf. `lem:qc-perturb`, l. 3144 |  |
| `K3Atoms.QuasiConvergence.Profile.Separated` | K3Atoms.QuasiConvergence | cf. `lem:qc-perturb`, l. 3144 |  |
| `K3Atoms.QuasiConvergence.Tower` | K3Atoms.QuasiConvergence | cf. `lem:qc-perturb`, l. 3144 |  |
| `K3Atoms.QuasiConvergence.close_withPhase` | K3Atoms.QuasiConvergence | cf. `lem:qc-perturb`, l. 3144 |  |
| `K3Atoms.QuasiConvergence.eventually_Z_ne_zero` | K3Atoms.QuasiConvergence | cf. `lem:qc-perturb`, l. 3144 |  |
| `K3Atoms.QuasiConvergence.norm_squash_sub_le` | K3Atoms.QuasiConvergence | cf. `lem:qc-perturb`, l. 3144 |  |
| `K3Atoms.RealPeriods.CycleData.period_ne_zero` | K3Atoms.RealPeriods | cf. l. 4740–4746 |  |
| `K3Atoms.RealPeriods.CycleData.re_period_pos` | K3Atoms.RealPeriods | cf. l. 4740–4746 |  |
| `K3Atoms.RealPeriods.periodA_re_pos` | K3Atoms.RealPeriods | cf. l. 4740–4746 |  |
| `K3Atoms.RealPeriods.periodB_im_pos` | K3Atoms.RealPeriods | cf. l. 4740–4746 |  |
| `K3Atoms.Reduction.Geometric` | K3Atoms.Reduction | cf. `cor:fourfold-reduction`, l. 3739 |  |
| `K3Atoms.Reduction.IsStable` | K3Atoms.Reduction | cf. `lem:serre-rotation`, l. 3622 |  |
| `K3Atoms.Reduction.isStable_shift_iff` | K3Atoms.Reduction | cf. `cor:fourfold-reduction`, l. 3739 |  |
| `K3Atoms.Reduction.isStable_slicing_shift_iff` | K3Atoms.Reduction | cf. `lem:serre-rotation`, l. 3622 |  |
| `K3Atoms.RotationSymmetry.GradedData.exp_mulVec_of_mulVec_eq_zero` | K3Atoms.RotationSymmetry | cf. `lem:z3-symmetry`, l. 2533 |  |
| `K3Atoms.RotationSymmetry.GradedData.iota_mul_iotaInv` | K3Atoms.RotationSymmetry | cf. `lem:z3-symmetry`, l. 2533 |  |
| `K3Atoms.Sectoriality.toyModel` | K3Atoms.Sectoriality | cf. l. 1199–1204 |  |
| `K3Atoms.Sectoriality.toyModel_not_oldSectorial` | K3Atoms.Sectoriality | cf. l. 1200–1204 |  |
| `K3Atoms.Sectoriality.toyModel_sectorial` | K3Atoms.Sectoriality | cf. `def:sectorial`, l. 1184 |  |
| `K3Atoms.Sectoriality.toyModel_splitSectorial` | K3Atoms.Sectoriality | cf. `def:sectorial`, l. 1184 |  |
| `K3Atoms.SectorialityLemma.toySect` | K3Atoms.SectorialityLemma | cf. `lem:sectoriality`, l. 1229 |  |
| `K3Atoms.SectorialityLemma.toySectData` | K3Atoms.SectorialityLemma | cf. `lem:sectoriality`, l. 1229 |  |
| `K3Atoms.SectorialityLemma.toySect_not_sectorial` | K3Atoms.SectorialityLemma | cf. l. 1194–1198 |  |
| `K3Atoms.SectorialityLemma.toySect_sectorial` | K3Atoms.SectorialityLemma | cf. `lem:sectoriality`, l. 1229 |  |
| `K3Atoms.SectorialityLemma.toySect_separated` | K3Atoms.SectorialityLemma | cf. `lem:sectoriality`, l. 1229 |  |
| `K3Atoms.SliceBetaPeriods.K10_eq` | K3Atoms.SliceBetaPeriods | cf. l. 5280–5285 |  |
| `K3Atoms.SliceBetaPeriods.K12_eq` | K3Atoms.SliceBetaPeriods | cf. l. 5280–5285 |  |
| `K3Atoms.SliceBetaPeriods.K14_eq` | K3Atoms.SliceBetaPeriods | cf. l. 5280–5285 |  |
| `K3Atoms.SliceBetaPeriods.K16_eq` | K3Atoms.SliceBetaPeriods | cf. l. 5280–5285 |  |
| `K3Atoms.SliceBetaPeriods.pathIntegral_rotPath` | K3Atoms.SliceBetaPeriods | cf. l. 6774–6782 |  |
| `K3Atoms.SliceBetaPeriods.perA_rot` | K3Atoms.SliceBetaPeriods | cf. l. 6774–6782 |  |
| `K3Atoms.SliceBetaPeriods.perB_rot` | K3Atoms.SliceBetaPeriods | cf. l. 6774–6782 |  |
| `K3Atoms.SliceBetaPeriods.perZ0_rot` | K3Atoms.SliceBetaPeriods | cf. l. 6774–6782 |  |
| `K3Atoms.SliceBetaPeriods.rotBranch` | K3Atoms.SliceBetaPeriods | cf. l. 6774–6782 |  |
| `K3Atoms.SliceBetaPeriods.rotPath` | K3Atoms.SliceBetaPeriods | cf. l. 6774–6782 |  |
| `K3Atoms.SplittingTaylor.splitting_wrong_cubic` | K3Atoms.SplittingTaylor | cf. l. 6645–6650 |  |
| `K3Atoms.SplittingTaylor.taylor3v2` | K3Atoms.SplittingTaylor | cf. l. 6645–6650 |  |
| `K3Atoms.StabilityElementary.FL_phase` | K3Atoms.StabilityElementary | cf. `prop:fourfold-obstruction`, l. 4076 |  |
| `K3Atoms.StabilityElementary.I0_ne_zero_before_wall` | K3Atoms.StabilityElementary | cf. `lem:prod-path`, l. 1824; `lem:gap-monotone`, l. 1512 |  |
| `K3Atoms.StabilityElementary.I0_ne_zero_of_gap_lt_two` | K3Atoms.StabilityElementary | cf. `lem:prod-path`, l. 1824; `lem:gap-monotone`, l. 1512 |  |
| `K3Atoms.StabilityElementary.L_rpow` | K3Atoms.StabilityElementary | cf. `lem:zero-sector`, l. 2765 |  |
| `K3Atoms.StabilityElementary.R_gt_one` | K3Atoms.StabilityElementary | cf. `prop:twisted-path`, l. 2927; `ques:G4`, l. 6203 |  |
| `K3Atoms.StabilityElementary.ZLPZ` | K3Atoms.StabilityElementary | cf. `prop:fourfold-obstruction`, l. 4076 |  |
| `K3Atoms.StabilityElementary.Z_EC` | K3Atoms.StabilityElementary | cf. `prop:fourfold-obstruction`, l. 4076 |  |
| `K3Atoms.StabilityElementary.Z_PL` | K3Atoms.StabilityElementary | cf. `prop:fourfold-obstruction`, l. 4076 |  |
| `K3Atoms.StabilityElementary.arg_Z_PL` | K3Atoms.StabilityElementary | cf. `prop:fourfold-obstruction`, l. 4076 |  |
| `K3Atoms.StabilityElementary.gap_even_of_I0_zero` | K3Atoms.StabilityElementary | cf. `lem:prod-path`, l. 1824; `lem:gap-monotone`, l. 1512 |  |
| `K3Atoms.StabilityElementary.indicial_roots` | K3Atoms.StabilityElementary | cf. `lem:zero-sector`, l. 2765 |  |
| `K3Atoms.StabilityElementary.nu_phases_feasible` | K3Atoms.StabilityElementary | cf. `prop:twisted-path`, l. 2927; `ques:G4`, l. 6203 |  |
| `K3Atoms.StabilityElementary.nu_phases_of_b` | K3Atoms.StabilityElementary | cf. `prop:twisted-path`, l. 2927; `ques:G4`, l. 6203 |  |
| `K3Atoms.StabilityElementary.tendsto_of_near_discrete` | K3Atoms.StabilityElementary | — |  |
| `K3Atoms.StabilityElementary.theta_iterate_rpow` | K3Atoms.StabilityElementary | cf. `lem:zero-sector`, l. 2765 |  |
| `K3Atoms.StabilityElementary.zero_sector_recurrence` | K3Atoms.StabilityElementary | cf. `lem:zero-sector`, l. 2765 |  |
| `K3Atoms.UniformSplitting.GapNeOne` | K3Atoms.UniformSplitting | cf. l. 1505–1508 |  |
| `K3Atoms.UniformSplitting.SplitModel` | K3Atoms.UniformSplitting | cf. `lem:P1-extent`, l. 1481; `lem:prod-extent`, l. 2002 |  |
| `K3Atoms.UniformSplitting.ext1_ne_zero_of_gap_one` | K3Atoms.UniformSplitting | cf. l. 1631–1635 |  |
| `K3Atoms.UniformSplitting.toy_prod_splitSectorial` | K3Atoms.UniformSplitting | cf. `lem:prod-extent`, l. 2002 |  |
| `K3Atoms.VorosContinuation.zetaContinuationOfExpansion` | K3Atoms.VorosContinuation | cf. l. 4988–4994 |  |
| `K3Atoms.VorosDictionary.mellin_dictionary` | K3Atoms.VorosDictionary | cf. l. 4988–4999 |  |
| `K3Atoms.VorosDictionary.voros_dictionary_fintype` | K3Atoms.VorosDictionary | cf. l. 4988–4999 |  |
| `K3Atoms.VorosExample.exContinuation` | K3Atoms.VorosExample | cf. l. 4988–4999 |  |
| `K3Atoms.VorosExample.exZero_zeta` | K3Atoms.VorosExample | cf. `eq:det-zeta-refl`, l. 5687 |  |
| `K3Atoms.VorosExample.exZeta_zero` | K3Atoms.VorosExample | cf. `eq:det-zeta0`, l. 4994 |  |
| `K3Atoms.VorosExample.exists_zetaContinuation_exZero` | K3Atoms.VorosExampleShift | cf. l. 4988–4999 |  |
| `K3Atoms.VorosExample.isLittleO_logCanonProd_exZero` | K3Atoms.VorosExampleShift | cf. l. 4988–4999 |  |
| `K3Atoms.VorosExample.voros_dictionary_exZero` | K3Atoms.VorosExampleShift | cf. l. 4988–4999 |  |
| `K3Atoms.VorosExample.exDet_zero_ne_sibuya` | K3Atoms.VorosExampleWKB | cf. `prop:det-log2`, l. 5791; `cor:det-golden`, l. 5824 |  |
| `K3Atoms.VorosExample.voros_of_wkb_exDet` | K3Atoms.VorosExampleWKB | cf. `prop:det-log2`, l. 5791 |  |
| `K3Atoms.VorosKernel.exp_voroKernel` | K3Atoms.VorosKernel | cf. `eq:det-zetanorm`, l. 5022 |  |
| `K3Atoms.VorosKernel.integral_voroKernel_div_mul_cpow` | K3Atoms.VorosKernel | cf. `eq:det-zetanorm`, l. 5022; l. 4988–4994 |  |
| `K3Atoms.VorosKernel.voroKernel` | K3Atoms.VorosKernel | cf. `eq:det-zetanorm`, l. 5022 |  |
| `K3Atoms.VorosMellin.CanonExpansion` | K3Atoms.VorosMellin | cf. l. 4988–4999 |  |
| `K3Atoms.VorosMellin.CanonExpansion.canonCont_eq_integral` | K3Atoms.VorosMellin | cf. l. 4988–4999 |  |
| `K3Atoms.VorosMellin.CanonExpansion.differentiableAt_canonCont` | K3Atoms.VorosMellin | cf. l. 4988–4999 |  |
| `K3Atoms.VorosMellin.CanonExpansion.differentiableOn_canonCont` | K3Atoms.VorosMellin | cf. l. 4988–4999 |  |
| `K3Atoms.VorosMellin.CanonExpansion.tendsto_mul_canonCont_sub_one` | K3Atoms.VorosMellin | cf. l. 4997–4999 |  |
| `K3Atoms.VorosMellin.CanonExpansion.tendsto_mul_canonCont_sub_zero` | K3Atoms.VorosMellin | cf. l. 4997–4999 |  |
| `K3Atoms.VorosMellin.CanonExpansion.tendsto_sq_mul_canonCont_one` | K3Atoms.VorosMellin | cf. l. 4997–4999 |  |
| `K3Atoms.VorosMellin.CanonExpansion.tendsto_sq_mul_canonCont_zero` | K3Atoms.VorosMellin | cf. `eq:det-zeta0`, l. 4994 |  |
| `K3Atoms.VorosMellin.canonCont` | K3Atoms.VorosMellin | cf. l. 4988–4999 |  |
| `K3Atoms.VorosMellin.canonPoles` | K3Atoms.VorosMellin | cf. l. 4988–4999 |  |
| `K3Atoms.VorosMellin.integral_canonTerms_mul_cpow` | K3Atoms.VorosMellin | cf. l. 4988–4999 |  |
| `K3Atoms.VorosMellin.tendsto_mul_mellin_indicator_Ioi_one` | K3Atoms.VorosMellin | cf. l. 4997–4999 |  |
| `K3Atoms.VorosSum.exp_logCanonProd` | K3Atoms.VorosSum | cf. `eq:det-zetanorm`, l. 5022 |  |
| `K3Atoms.VorosSum.integral_logCanonProd_mul_cpow` | K3Atoms.VorosSum | cf. l. 4988–4994; `eq:det-zetanorm`, l. 5022 |  |
| `K3Atoms.VorosSum.logCanonProd` | K3Atoms.VorosSum | cf. `eq:det-zetanorm`, l. 5022 |  |
| `K3Atoms.VorosSum.voroLog` | K3Atoms.VorosSum | cf. `eq:det-zetanorm`, l. 5022 |  |
| `K3Atoms.ZetaSign.wrong_sign_forces_zeta_one_zero` | K3Atoms.ZetaSign | cf. `eq:det-zetanorm`, l. 5022 |  |

