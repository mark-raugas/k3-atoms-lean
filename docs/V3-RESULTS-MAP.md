# K3Atoms ↔ arXiv:2608.12191v3: results map

Line numbers refer to `main.tex` of the arXiv **v3** source of arXiv:2608.12191 (the "TeX source" download of v3). Generated from the `v3:` tags in the Lean docstrings by `scripts/check_v3_refs.py MAIN_TEX --map docs/V3-RESULTS-MAP.md`; do not edit by hand.

A label row gives the line of its `\label`; a row `l. N–M` is an unlabelled span of text containing the claim. "Beyond" lists Lean results with no printed counterpart in v3, with the passage they relate to. The Caveat column copies the `v3-note:` of a declaration: how its statement relates to the tagged claim (inputs taken as hypotheses, weaker forms, what is not modelled). Rows without a caveat formalize the tagged claim as stated, in the setting described by the module docstring (an abstract model, or cited classical inputs taken as hypotheses).

926 tagged declarations, 395 paper references, 240 beyond-the-paper tags.

## 1 Introduction

### Formalization

| Reference | v3 line | Lean declaration(s) | Module | Caveat |
|---|---|---|---|---|
| l. 454–456 | 454–456 | `K3Atoms.ProdResonance.ProdPhaseData.resonance_single_wall`, `K3Atoms.ProdResonance.ProdPhaseData.resonance_single_wall_K0` | K3Atoms.ProdResonance | `resonance_single_wall`: Conditional on `GapHyp` for the factor gap (as `EntryTime.resonance_single_wall`) and on `ProdPhaseData` (eq:prodZ with lifted phases, continuous and normalised at `0⁺`); `γ₁ = γ₂ = g` is derived. Wall-time and region bookkeeping of parts (2)-(3) only.; `resonance_single_wall_K0`: Conditional on `K0Input` for the factor gap and on `ProdPhaseData`; `γ₁ = γ₂ = g` is derived. Wall-time and region bookkeeping of parts (2)-(3) only. |

## 3 Conventions and preliminaries

### 3.1 Hearts, stability conditions, and quasi-convergence

| Reference | v3 line | Lean declaration(s) | Module | Caveat |
|---|---|---|---|---|
| l. 910–912 | 910–912 | `K3Atoms.KrzSelection.SelectionData.Geometric` | K3Atoms.KrzSelection |  |
| l. 914–915 | 914–915 | `K3Atoms.ExtExceptional.Exceptional` | K3Atoms.ExtExceptional |  |
| l. 914–917 | 914–917 | `K3Atoms.ExtExceptional.ExtExc` | K3Atoms.ExtExceptional |  |
| l. 921–922 | 921–922 | `K3Atoms.ExtExceptional.Strong` | K3Atoms.ExtExceptional |  |
| l. 921–926 | 921–926 | `K3Atoms.ExtExceptional.extExceptional_shift_iff` | K3Atoms.ExtExceptional |  |
| l. 930–937 | 930–937 | `K3Atoms.QuasiConvergence.Profile.QuasiConvergent` | K3Atoms.QuasiConvergence |  |

### 3.2 Quantum central charge paths

| Reference | v3 line | Lean declaration(s) | Module | Caveat |
|---|---|---|---|---|
| l. 982–985 | 982–985 | `K3Atoms.LiftUniqueness.lift_unique`, `K3Atoms.LiftUniqueness.lift_unique_Ici` | K3Atoms.LiftUniqueness |  |

### 3.3 Glued chambers, sectoriality, binding objects

| Reference | v3 line | Lean declaration(s) | Module | Caveat |
|---|---|---|---|---|
| `def:sectorial` | 1050 | `K3Atoms.Sectoriality.Sectorial`, `K3Atoms.Sectoriality.SplitSectorial`, `K3Atoms.Sectoriality.sectorial_of_splitSectorial`, `K3Atoms.SectorialityLemma.HeartSplitSectorial` | K3Atoms.Sectoriality, K3Atoms.SectorialityLemma |  |
| l. 1060–1064 | 1060–1064 | `K3Atoms.Sectoriality.exists_shifts_semistable_sum_iff` | K3Atoms.Sectoriality | `exists_shifts_semistable_sum_iff`: Repackages the model axiom `semistable_sum` (a sum of semistables is semistable iff the phases agree). The Lean statement shifts the two summands separately (`E₁[j] ⊕ E₂[k]`); a common shift of `E₁ ⊕ E₂` would not suffice. |
| l. 1062–1064 | 1062–1064 | `K3Atoms.PhaseAlignment.aligned_iff_int` | K3Atoms.PhaseAlignment |  |
| l. 1065–1066 | 1065–1066 | `K3Atoms.Sectoriality.sectorial_of_splitSectorial` | K3Atoms.Sectoriality |  |
| l. 1065–1070 | 1065–1070 | `K3Atoms.Sectoriality.Model` | K3Atoms.Sectoriality |  |
| l. 1066–1070 | 1066–1070 | `K3Atoms.Sectoriality.OldSectorial`, `K3Atoms.Sectoriality.not_oldSectorial_of_aligned` | K3Atoms.Sectoriality |  |
| l. 1071–1077 | 1071–1077 | `K3Atoms.P1Classes.P1_lineBundle_single_factor_iff`, `K3Atoms.SectorialityLemma.Binding` | K3Atoms.P1Classes, K3Atoms.SectorialityLemma |  |

### 3.4 The Sectoriality Lemma

| Reference | v3 line | Lean declaration(s) | Module | Caveat |
|---|---|---|---|---|
| l. 1088–1093 | 1088–1093 | `K3Atoms.SectorialityLemma.SectData` | K3Atoms.SectorialityLemma |  |
| `lem:sectoriality` | 1095 | `K3Atoms.SectorialityLemma.window`, `K3Atoms.SectorialityLemma.Separated`, `K3Atoms.SectorialityLemma.SectData`, `K3Atoms.SectorialityLemma.separated_of_sup_lt_inf`, `K3Atoms.SectorialityLemma.semistable_mem_factor`, `K3Atoms.SectorialityLemma.stable_stableI`, `K3Atoms.SectorialityLemma.semistable_semistableI`, `K3Atoms.SectorialityLemma.heartSplitSectorial`, `K3Atoms.SectorialityLemma.no_binding`, `K3Atoms.SectorialityLemma.sectoriality_lemma` | K3Atoms.SectorialityLemma |  |
| `lem:orth` | 1154 | `K3Atoms.Gluing.GluedHeart`, `K3Atoms.Gluing.GluedHeart.OrthHyp`, `K3Atoms.Gluing.GluedHeart.orth_decomp`, `K3Atoms.Gluing.GluedHeart.stableA_iff_stableI`, `K3Atoms.Gluing.GluedHeart.dsum_inHeart`, `K3Atoms.Gluing.GluedHeart.orth_sectorial`, `K3Atoms.Gluing.GluedHeart.orth_stable_iff`, `K3Atoms.Gluing.EntryEnv.OrthHyp`, `K3Atoms.KrzSelection.sel_of_orth`, `K3Atoms.SectorialityLemma.orth_semistableA_iff_semistableI`, `K3Atoms.SectorialityLemma.orth_heartSplitSectorial`, `K3Atoms.SectorialityLemma.orth_semistable_iff` | K3Atoms.Gluing, K3Atoms.KrzSelection, K3Atoms.SectorialityLemma |  |
| l. 1174–1176 | 1174–1176 | `K3Atoms.Gluing.GluedHeart.InHeart` | K3Atoms.Gluing |  |
| l. 1177–1183 | 1177–1183 | `K3Atoms.Gluing.GluedHeart.orth_decomp` | K3Atoms.Gluing |  |
| l. 1183–1190 | 1183–1190 | `K3Atoms.Gluing.GluedHeart.sub_mem` | K3Atoms.Gluing |  |
| l. 1190–1192 | 1190–1192 | `K3Atoms.Gluing.GluedHeart.stableA_iff_stableI` | K3Atoms.Gluing |  |
| l. 1192–1193 | 1192–1193 | `K3Atoms.Gluing.GluedHeart.orth_sectorial` | K3Atoms.Gluing |  |
| `prop:entry-criterion` | 1209 | `K3Atoms.Gluing.EntryEnv`, `K3Atoms.Gluing.EntryEnv.Criterion`, `K3Atoms.Gluing.EntryEnv.entry_criterion`, `K3Atoms.Gluing.EntryGlue.orthHyp` | K3Atoms.Gluing |  |
| l. 1216–1218 | 1216–1218 | `K3Atoms.Gluing.EntryEnv.k` | K3Atoms.Gluing |  |
| l. 1236 | 1236 | `K3Atoms.Gluing.EntryEnv.k`, `K3Atoms.Gluing.EntryEnv.k_bounds` | K3Atoms.Gluing |  |
| l. 1236–1238 | 1236–1238 | `K3Atoms.Gluing.EntryEnv.InHeartT` | K3Atoms.Gluing |  |
| l. 1242–1257 | 1242–1257 | `K3Atoms.Gluing.EntryEnv.OrthHyp`, `K3Atoms.Gluing.EntryGlue` | K3Atoms.Gluing |  |

## 4 The projective line

| Reference | v3 line | Lean declaration(s) | Module | Caveat |
|---|---|---|---|---|
| l. 1274–1277 | 1274–1277 | `K3Atoms.MirrorModels.P1_critical`, `K3Atoms.MirrorModels.Wu`, `K3Atoms.MirrorModels.P1_crit_values`, `K3Atoms.MirrorModels.P1_deriv_x` | K3Atoms.MirrorModels | `P1_critical`: Algebra only (the expressions `1 − q/x²` and `x + q/x` are written out); the computed derivatives are `P1_deriv_x`, `P1_crit_values`, `deriv_deriv_Wu`. |
| `conv:P1` | 1293 | `K3Atoms.MirrorModels.P1_critical`, `K3Atoms.MirrorModels.P1_crit_values` | K3Atoms.MirrorModels | `P1_critical`: Algebra only (the expressions `1 − q/x²` and `x + q/x` are written out); the computed derivatives are `P1_deriv_x`, `P1_crit_values`, `deriv_deriv_Wu`. |
| `eq:sdef` | 1298 | `K3Atoms.MirrorModels.phase_slope_gap` | K3Atoms.MirrorModels |  |
| `eq:gap` | 1314 | `K3Atoms.GapMonotone.K0Input`, `K3Atoms.MirrorModels.phase_slope_gap`, `K3Atoms.ProdResonance.ProdPhaseData.gap` | K3Atoms.GapMonotone, K3Atoms.MirrorModels, K3Atoms.ProdResonance | `K0Input`: The fields are DLMF facts true of the principal-branch `K₀`, `I₀`. All are proved for `Complex.besselK₀`, `Complex.besselI 0`, `F := gapF`: all but `lift`, `g_cont`, `g_zero` in `K3Atoms.BesselK0Input` (`K0Input.ofBessel`), and the existence of a gap `g` with those three in `K3Atoms.BesselK0Gap` (`exists_gap_lift`, `K0Input.gap_monotone_besselK₀'`, which also gives the asymptote with the constant `1/2` and real-analyticity of `g`). |
| `lem:P1-extent` | 1347 | `K3Atoms.UniformSplitting.GapGtOne`, `K3Atoms.UniformSplitting.p1_gap`, `K3Atoms.UniformSplitting.SplitModel.uniform_splitting` | K3Atoms.UniformSplitting | `uniform_splitting`: The stable spectrum (the stable objects are the shifts of the `E_i`, the first sentence of the tagged statements) is the input field `spectrum`; proved here is the split-sectoriality clause, given the spectrum. |
| l. 1362–1370 | 1362–1370 | `K3Atoms.UniformSplitting.SplitModel.indecomposable_semistable`, `K3Atoms.UniformSplitting.SplitModel.no_new_stable` | K3Atoms.UniformSplitting | `indecomposable_semistable`: Given the input field `spectrum` (stables = shifts of the `E_i`); at an alignment the spectrum itself comes from Lemma `lem:orth`, not from this theorem.; `no_new_stable`: The pseudo-wall step only: the stable spectrum (field `spectrum`) and closedness of semistability (`hsemi`) are inputs. |
| l. 1366–1369 | 1366–1369 | `K3Atoms.UniformSplitting.homP1` | K3Atoms.UniformSplitting |  |
| l. 1371–1374 | 1371–1374 | `K3Atoms.UniformSplitting.ext1_zero_of_equal_phase`, `K3Atoms.UniformSplitting.SplitModel.eq_bigSum_of_filt`, `K3Atoms.UniformSplitting.SplitModel.eq_bigSum_jh` | K3Atoms.UniformSplitting |  |
| `lem:gap-monotone` | 1378 | `K3Atoms.BesselK0Estimates.norm_gapF_add_le`, `K3Atoms.BesselK0Estimates.abs_re_gapF_sub_le`, `K3Atoms.BesselK0Estimates.norm_gapF_le_log_sq`, `K3Atoms.BesselK0Estimates.abs_re_gapF_le_log_sq`, `K3Atoms.BesselK0Gap.analyticOnNhd_gap`, `K3Atoms.BesselK0Gap.abs_gap_sub_le_besselK₀`, `K3Atoms.BesselK0Gap.tendsto_gap_sub_besselK₀`, `K3Atoms.GapMonotone.K0Input.gap_monotone_besselK₀'`, `K3Atoms.GapMonotone.K0Input.gap_monotone_besselK₀`, `K3Atoms.EntryTime.GapHyp`, `K3Atoms.EntryTime.GapHyp.strictMonoOn`, `K3Atoms.EntryTime.GapHyp.exists_unique_crossing`, `K3Atoms.EntryTime.GapHyp.τ₀`, `K3Atoms.EntryTime.entry_time_t`, `K3Atoms.GapMonotone.BesselGapInput`, `K3Atoms.GapMonotone.BesselGapInput.reF_pos`, `K3Atoms.GapMonotone.gap_eq_of_reflect_upper`, `K3Atoms.GapMonotone.gap_eq_of_reflect`, `K3Atoms.GapMonotone.K0Input`, `K3Atoms.GapMonotone.K0Input.gap_monotone`, `K3Atoms.GapMonotone.K0Input.τ₀_reflect` | K3Atoms.BesselK0Estimates, K3Atoms.BesselK0Gap, K3Atoms.BesselK0Input, K3Atoms.EntryTime, K3Atoms.GapMonotone | `norm_gapF_le_log_sq`: v3 states `Re F(w) = O(1/log²\|w\|)` as `w → 0` in the closed upper half-plane; the bound holds for `\|F\|` and in a full punctured neighbourhood of `0`.; `abs_gap_sub_le_besselK₀`: The route avoids v3's sharper claims (`F = −(2i/π)w + O(1/\|w\|)` uniformly, `Re F = O(1/log²\|w\|)` at `0`, continuity in `ψ` up to `[0, π]`): Cauchy's theorem for `F ∘ exp` on an annular sector reduces the constant to the positive axis, where `arg S = arg ρ − π/2` exactly, `ρ = i e^{2w} S`, `S = Q(−w)/Q(w)`; only the first-order uniform asymptotics of `K₀` are used.; `gap_monotone_besselK₀'`: `K₀ := Complex.besselK₀`, `I₀ := Complex.besselI 0`; no hypotheses remain. The symmetry `τ₀(π − ψ) = τ₀(ψ)` is `K0Input.τ₀_reflect`; real-analyticity is `analyticOnNhd_gap`.; `gap_monotone_besselK₀`: `K₀ := Complex.besselK₀`, `I₀ := Complex.besselI 0`; the lift is a hypothesis here; its existence is `BesselK0Gap.exists_gap_lift`, and `K0Input.gap_monotone_besselK₀'` is the hypothesis-free form.; `gap_eq_of_reflect_upper`: Takes the reflection as a hypothesis; for the actual `F` it is derived (`K0Input.F_reflect`, `K0Input.τ₀_reflect`).; `gap_eq_of_reflect`: Takes the reflection as a hypothesis; for the actual `F` it is derived (`K0Input.F_reflect`, `K0Input.τ₀_reflect`).; `K0Input`: The fields are DLMF facts true of the principal-branch `K₀`, `I₀`. All are proved for `Complex.besselK₀`, `Complex.besselI 0`, `F := gapF`: all but `lift`, `g_cont`, `g_zero` in `K3Atoms.BesselK0Input` (`K0Input.ofBessel`), and the existence of a gap `g` with those three in `K3Atoms.BesselK0Gap` (`exists_gap_lift`, `K0Input.gap_monotone_besselK₀'`, which also gives the asymptote with the constant `1/2` and real-analyticity of `g`). |
| l. 1394–1400 | 1394–1400 | `K3Atoms.GapMonotone.K0Input.hasDerivAt` | K3Atoms.GapMonotone |  |
| l. 1401–1404 | 1401–1404 | `K3Atoms.GapMonotone.K0Input.differentiableOn_F` | K3Atoms.GapMonotone |  |
| l. 1404–1406 | 1404–1406 | `K3Atoms.GapMonotone.re_boundary`, `K3Atoms.GapMonotone.K0Input.boundary` | K3Atoms.GapMonotone |  |
| l. 1406–1411 | 1406–1411 | `K3Atoms.GapMonotone.K0Input.bounded_below` | K3Atoms.GapMonotone |  |
| l. 1407–1408 | 1407–1408 | `K3Atoms.BesselK0Estimates.norm_gapF_add_le` | K3Atoms.BesselK0Estimates |  |
| l. 1407–1409 | 1407–1409 | `K3Atoms.BesselK0Estimates.abs_re_gapF_sub_le` | K3Atoms.BesselK0Estimates |  |
| l. 1409–1412 | 1409–1412 | `K3Atoms.GapMonotone.BesselGapInput.exists_re_ne_zero` | K3Atoms.GapMonotone |  |
| l. 1409–1413 | 1409–1413 | `K3Atoms.GapMonotone.re_nonneg_upperHalfPlane`, `K3Atoms.GapMonotone.re_pos_upperHalfPlane` | K3Atoms.GapMonotone |  |
| l. 1409–1414 | 1409–1414 | `K3Atoms.GapMonotone.BesselGapInput.reF_pos` | K3Atoms.GapMonotone |  |
| l. 1415 | 1415 | `K3Atoms.BesselK0Gap.analyticOnNhd_gap`, `K3Atoms.GapMonotone.K0Input.gap_monotone_besselK₀'` | K3Atoms.BesselK0Gap | `gap_monotone_besselK₀'`: `K₀ := Complex.besselK₀`, `I₀ := Complex.besselI 0`; no hypotheses remain. The symmetry `τ₀(π − ψ) = τ₀(ψ)` is `K0Input.τ₀_reflect`; real-analyticity is `analyticOnNhd_gap`. |
| l. 1415–1416 | 1415–1416 | `K3Atoms.GapMonotone.K0Input.small` | K3Atoms.GapMonotone |  |
| l. 1416–1419 | 1416–1419 | `K3Atoms.GapMonotone.K0Input.large` | K3Atoms.GapMonotone |  |
| l. 1420–1421 | 1420–1421 | `K3Atoms.BesselK0Estimates.norm_gapF_add_le` | K3Atoms.BesselK0Estimates |  |
| l. 1422 | 1422 | `K3Atoms.BesselK0Estimates.norm_gapF_le_log_sq`, `K3Atoms.BesselK0Estimates.abs_re_gapF_le_log_sq` | K3Atoms.BesselK0Estimates | `norm_gapF_le_log_sq`: v3 states `Re F(w) = O(1/log²\|w\|)` as `w → 0` in the closed upper half-plane; the bound holds for `\|F\|` and in a full punctured neighbourhood of `0`. |
| l. 1452–1453 | 1452–1453 | `K3Atoms.GapMonotone.K0Input.large` | K3Atoms.GapMonotone |  |
| l. 1453–1455 | 1453–1455 | `K3Atoms.GapMonotone.re_reflect`, `K3Atoms.GapMonotone.gap_eq_of_reflect_upper`, `K3Atoms.GapMonotone.gap_eq_of_reflect`, `K3Atoms.GapMonotone.K0Input.K0_reflect`, `K3Atoms.GapMonotone.K0Input.F_reflect`, `K3Atoms.GapMonotone.K0Input.τ₀_reflect` | K3Atoms.GapMonotone | `gap_eq_of_reflect_upper`: Takes the reflection as a hypothesis; for the actual `F` it is derived (`K0Input.F_reflect`, `K0Input.τ₀_reflect`).; `gap_eq_of_reflect`: Takes the reflection as a hypothesis; for the actual `F` it is derived (`K0Input.F_reflect`, `K0Input.τ₀_reflect`). |
| `prop:P1-entry` | 1485 | `K3Atoms.EntryTime.entry_time_t`, `K3Atoms.GapMonotone.BesselGapInput.entry_time_t`, `K3Atoms.GapMonotone.K0Input.entry_time_t`, `K3Atoms.P1Classes.P1_lineBundle_binding_iff` | K3Atoms.EntryTime, K3Atoms.GapMonotone, K3Atoms.P1Classes |  |
| l. 1520–1525 | 1520–1525 | `K3Atoms.P1Classes.P1_lineBundle_class`, `K3Atoms.P1Classes.P1_skyscraper_class` | K3Atoms.P1Classes |  |
| l. 1520–1527 | 1520–1527 | `K3Atoms.P1Classes.chO`, `K3Atoms.P1Classes.P1_lineBundle_binding_iff`, `K3Atoms.P1Classes.P1_lineBundle_single_factor_iff` | K3Atoms.P1Classes |  |

## 5 The product at resonance

| Reference | v3 line | Lean declaration(s) | Module | Caveat |
|---|---|---|---|---|
| l. 1586–1589 | 1586–1589 | `K3Atoms.MirrorModels.P1xP1_critical`, `K3Atoms.MirrorModels.W2`, `K3Atoms.MirrorModels.P1xP1_crit`, `K3Atoms.MirrorModels.P1xP1_crit_data` | K3Atoms.MirrorModels | `P1xP1_critical`: Algebra only; the computed critical point, log-Hessian and determinant are `P1xP1_crit_data`. |

### 5.1 Homological bookkeeping

| Reference | v3 line | Lean declaration(s) | Module | Caveat |
|---|---|---|---|---|
| `lem:ext` | 1629 | `K3Atoms.ExtExceptional.homP1P1`, `K3Atoms.ExtExceptional.homP1P1_exceptional`, `K3Atoms.ExtExceptional.homP1P1_strong`, `K3Atoms.KunnethTables.rhom_collection`, `K3Atoms.KunnethTables.orthogonal_middle` | K3Atoms.ExtExceptional, K3Atoms.KunnethTables | `rhom_collection`: Strong exceptional only. Fullness (generation of `D^b(ℙ¹ × ℙ¹)`) is not formalised: Mathlib has no bounded derived category of coherent sheaves and no Beilinson resolution, and an abstract model with generation as a field would assume the claim. Its K-theoretic consequence (the four classes are a `ℤ`-basis of the Chern-character lattice) is `collection_K0_basis`. |
| l. 1654–1656 | 1654–1656 | `K3Atoms.KunnethTables.rhom_O_neg_one_left`, `K3Atoms.KunnethTables.rhom_O_neg_one_right`, `K3Atoms.KunnethTables.backward_has_neg_one` | K3Atoms.KunnethTables |  |

### 5.2 The path

| Reference | v3 line | Lean declaration(s) | Module | Caveat |
|---|---|---|---|---|
| `eq:prodZ` | 1677 | `K3Atoms.ProdResonance.ProdPhaseData` | K3Atoms.ProdResonance |  |
| l. 1685–1688 | 1685–1688 | `K3Atoms.ExtExceptional.prodPhases` | K3Atoms.ExtExceptional |  |
| `lem:prod-path` | 1690 | `K3Atoms.EntryTime.resonance_single_wall`, `K3Atoms.ExtExceptional.ProdCase`, `K3Atoms.ExtExceptional.prodGlued_iff`, `K3Atoms.GapMonotone.BesselGapInput.resonance_single_wall`, `K3Atoms.GapMonotone.K0Input.resonance_single_wall`, `K3Atoms.LiftUniqueness.lift_unique_Ioi`, `K3Atoms.ProdResonance.ProdPhaseData.resonance_single_wall`, `K3Atoms.ProdResonance.ProdPhaseData.resonance_single_wall_K0` | K3Atoms.EntryTime, K3Atoms.ExtExceptional, K3Atoms.GapMonotone, K3Atoms.LiftUniqueness, K3Atoms.ProdResonance | `resonance_single_wall`: Takes `γ₁ = γ₂ = g` as hypotheses; they are derived from eq:prodZ (with lifted phases normalised at `0⁺`) in `ProdResonance.ProdPhaseData.γ_eq_gap`, and the derived form is `ProdResonance.ProdPhaseData.resonance_single_wall`. Only the wall-time and selection-region bookkeeping of parts (2)-(3) is formalised; part (1) and the degenerate heart at `t₀` are not.; `resonance_single_wall`: Takes `γ₁ = γ₂ = g` as hypotheses; they are derived from eq:prodZ (with lifted phases normalised at `0⁺`) in `ProdResonance.ProdPhaseData.γ_eq_gap`, and the derived form is `ProdResonance.ProdPhaseData.resonance_single_wall`. Only the wall-time and selection-region bookkeeping of parts (2)-(3) is formalised; part (1) and the degenerate heart at `t₀` are not.; `resonance_single_wall`: Takes `γ₁ = γ₂ = g` as hypotheses; they are derived from eq:prodZ (with lifted phases normalised at `0⁺`) in `ProdResonance.ProdPhaseData.γ_eq_gap`, and the derived form is `ProdResonance.ProdPhaseData.resonance_single_wall`. Only the wall-time and selection-region bookkeeping of parts (2)-(3) is formalised; part (1) and the degenerate heart at `t₀` are not.; `resonance_single_wall`: Conditional on `GapHyp` for the factor gap (as `EntryTime.resonance_single_wall`) and on `ProdPhaseData` (eq:prodZ with lifted phases, continuous and normalised at `0⁺`); `γ₁ = γ₂ = g` is derived. Wall-time and region bookkeeping of parts (2)-(3) only.; `resonance_single_wall_K0`: Conditional on `K0Input` for the factor gap and on `ProdPhaseData`; `γ₁ = γ₂ = g` is derived. Wall-time and region bookkeeping of parts (2)-(3) only. |
| l. 1702–1709 | 1702–1709 | `K3Atoms.ExtExceptional.ProdCase` | K3Atoms.ExtExceptional |  |
| l. 1708–1709 | 1708–1709 | `K3Atoms.ExtExceptional.prodGlued_diag_iff` | K3Atoms.ExtExceptional |  |
| l. 1742–1746 | 1742–1746 | `K3Atoms.ExtExceptional.GluedFromShifts` | K3Atoms.ExtExceptional |  |
| l. 1773–1775 | 1773–1775 | `K3Atoms.LiftUniqueness.lift_unique_Ioi` | K3Atoms.LiftUniqueness |  |

### 5.3 Exact consequences of the swap symmetry

| Reference | v3 line | Lean declaration(s) | Module | Caveat |
|---|---|---|---|---|
| `lem:swap` | 1783 | `K3Atoms.LiftUniqueness.lift_symm`, `K3Atoms.MirrorModels.P1xP1_swap`, `K3Atoms.P1Classes.P1xP1_delta_class`, `K3Atoms.ProdResonance.ProdPhaseData.phase_locked` | K3Atoms.LiftUniqueness, K3Atoms.MirrorModels, K3Atoms.P1Classes, K3Atoms.ProdResonance | `lift_symm`: Proves `τ σ_t = σ_t`; the step from it to the equal phases `φ_t(O(0,1)) = φ_t(O(1,0))` of `lem:swap`(2) is not modelled (the equal phases themselves are derived from eq:prodZ, by another route, in `ProdResonance.ProdPhaseData.phase_locked`).; `P1xP1_swap`: Only the clause "`τ` preserves `W`" of `lem:swap`; eq:locking is `ProdResonance.ProdPhaseData.locking` (from eq:prodZ); `Z_t(δ) ≡ 0` on `K₀` is not formalised.; `phase_locked`: Equal lifted phases, from eq:locking, continuity and the normalisation at `0⁺`; the stability of the two objects (Lemma `lem:prod-path`(5)) is not modelled. |
| `eq:locking` | 1789 | `K3Atoms.ProdResonance.ProdPhaseData.locking` | K3Atoms.ProdResonance |  |
| l. 1813–1818 | 1813–1818 | `K3Atoms.LiftUniqueness.lift_symm`, `K3Atoms.ProdResonance.ProdPhaseData.phase_locked` | K3Atoms.LiftUniqueness, K3Atoms.ProdResonance | `lift_symm`: Proves `τ σ_t = σ_t`; the step from it to the equal phases `φ_t(O(0,1)) = φ_t(O(1,0))` of `lem:swap`(2) is not modelled (the equal phases themselves are derived from eq:prodZ, by another route, in `ProdResonance.ProdPhaseData.phase_locked`).; `phase_locked`: Equal lifted phases, from eq:locking, continuity and the normalisation at `0⁺`; the stability of the two objects (Lemma `lem:prod-path`(5)) is not modelled. |

### 5.4 Asymptotics and chamber entry

| Reference | v3 line | Lean declaration(s) | Module | Caveat |
|---|---|---|---|---|
| l. 1858–1863 | 1858–1863 | `K3Atoms.ProdResonance.ProdPhaseData`, `K3Atoms.ProdResonance.ProdPhaseData.γ₁_eq`, `K3Atoms.ProdResonance.ProdPhaseData.γ₂_eq`, `K3Atoms.ProdResonance.ProdPhaseData.γ_eq_gap` | K3Atoms.ProdResonance |  |
| `lem:prod-extent` | 1868 | `K3Atoms.UniformSplitting.GapGtOne`, `K3Atoms.UniformSplitting.prod_gap`, `K3Atoms.UniformSplitting.SplitModel.uniform_splitting` | K3Atoms.UniformSplitting | `uniform_splitting`: The stable spectrum (the stable objects are the shifts of the `E_i`, the first sentence of the tagged statements) is the input field `spectrum`; proved here is the split-sectoriality clause, given the spectrum. |
| l. 1899–1903 | 1899–1903 | `K3Atoms.UniformSplitting.SplitModel.no_new_stable` | K3Atoms.UniformSplitting | `no_new_stable`: The pseudo-wall step only: the stable spectrum (field `spectrum`) and closedness of semistability (`hsemi`) are inputs. |
| l. 1903 | 1903 | `K3Atoms.UniformSplitting.SplitModel.indecomposable_semistable` | K3Atoms.UniformSplitting | `indecomposable_semistable`: Given the input field `spectrum` (stables = shifts of the `E_i`); at an alignment the spectrum itself comes from Lemma `lem:orth`, not from this theorem. |
| l. 1904–1910 | 1904–1910 | `K3Atoms.UniformSplitting.prod_ext1_zero` | K3Atoms.UniformSplitting |  |
| l. 1907–1910 | 1907–1910 | `K3Atoms.UniformSplitting.ext1_zero_of_equal_phase`, `K3Atoms.UniformSplitting.ext1_zero_of_equal_phase_symm` | K3Atoms.UniformSplitting |  |
| `prop:prod-entry` | 1913 | `K3Atoms.EntryTime.resonance_single_wall`, `K3Atoms.GapMonotone.BesselGapInput.resonance_single_wall`, `K3Atoms.GapMonotone.K0Input.resonance_single_wall`, `K3Atoms.ProdResonance.ProdPhaseData.γ_eq_gap`, `K3Atoms.ProdResonance.ProdPhaseData.resonance_single_wall`, `K3Atoms.ProdResonance.ProdPhaseData.resonance_single_wall_K0` | K3Atoms.EntryTime, K3Atoms.GapMonotone, K3Atoms.ProdResonance | `resonance_single_wall`: Takes `γ₁ = γ₂ = g` as hypotheses; they are derived from eq:prodZ (with lifted phases normalised at `0⁺`) in `ProdResonance.ProdPhaseData.γ_eq_gap`, and the derived form is `ProdResonance.ProdPhaseData.resonance_single_wall`. Only the wall-time and selection-region bookkeeping of parts (2)-(3) is formalised; part (1) and the degenerate heart at `t₀` are not.; `resonance_single_wall`: Takes `γ₁ = γ₂ = g` as hypotheses; they are derived from eq:prodZ (with lifted phases normalised at `0⁺`) in `ProdResonance.ProdPhaseData.γ_eq_gap`, and the derived form is `ProdResonance.ProdPhaseData.resonance_single_wall`. Only the wall-time and selection-region bookkeeping of parts (2)-(3) is formalised; part (1) and the degenerate heart at `t₀` are not.; `resonance_single_wall`: Takes `γ₁ = γ₂ = g` as hypotheses; they are derived from eq:prodZ (with lifted phases normalised at `0⁺`) in `ProdResonance.ProdPhaseData.γ_eq_gap`, and the derived form is `ProdResonance.ProdPhaseData.resonance_single_wall`. Only the wall-time and selection-region bookkeeping of parts (2)-(3) is formalised; part (1) and the degenerate heart at `t₀` are not.; `resonance_single_wall`: Conditional on `GapHyp` for the factor gap (as `EntryTime.resonance_single_wall`) and on `ProdPhaseData` (eq:prodZ with lifted phases, continuous and normalised at `0⁺`); `γ₁ = γ₂ = g` is derived. Wall-time and region bookkeeping of parts (2)-(3) only.; `resonance_single_wall_K0`: Conditional on `K0Input` for the factor gap and on `ProdPhaseData`; `γ₁ = γ₂ = g` is derived. Wall-time and region bookkeeping of parts (2)-(3) only. |
| l. 1944–1946 | 1944–1946 | `K3Atoms.EntryTime.resonance_single_wall` | K3Atoms.EntryTime | `resonance_single_wall`: Takes `γ₁ = γ₂ = g` as hypotheses; they are derived from eq:prodZ (with lifted phases normalised at `0⁺`) in `ProdResonance.ProdPhaseData.γ_eq_gap`, and the derived form is `ProdResonance.ProdPhaseData.resonance_single_wall`. Only the wall-time and selection-region bookkeeping of parts (2)-(3) is formalised; part (1) and the degenerate heart at `t₀` are not. |
| `rem:koszul` | 1999 | `K3Atoms.P1Classes.P1xP1_point_class` | K3Atoms.P1Classes |  |

## 6 The perturbed resonance

| Reference | v3 line | Lean declaration(s) | Module | Caveat |
|---|---|---|---|---|
| `eq:splitting` | 2038 | `K3Atoms.SplittingTaylor.splitting`, `K3Atoms.SplittingTaylor.splitting_isBigO` | K3Atoms.SplittingTaylor | `splitting`: The definition; its derivation from `u = 2m(s₁e^{iε/2} + s₂)` with the matching of `O(0,1)`, `O(1,0)` is not checked (only the Taylor part is). |

### 6.2 Wall splitting

| Reference | v3 line | Lean declaration(s) | Module | Caveat |
|---|---|---|---|---|
| l. 2093–2102 | 2093–2102 | `K3Atoms.EntryTime.detuned_two_walls` | K3Atoms.EntryTime |  |
| l. 2102–2103 | 2102–2103 | `K3Atoms.WallSplitting.separation_isBigO` | K3Atoms.WallSplitting |  |
| l. 2105–2106 | 2105–2106 | `K3Atoms.WallSplitting.deriv_zero_of_symm`, `K3Atoms.WallSplitting.separation_isBigO_sq` | K3Atoms.WallSplitting | `deriv_zero_of_symm`: `τ₀(π − ψ) = τ₀(ψ)` is assumed for all real `ψ` (harmless: a symmetric extension exists and the conclusion is local at `π/2`); smoothness of `τ₀` is an input, as in the paper.; `separation_isBigO_sq`: `τ₀(π − ψ) = τ₀(ψ)` is assumed for all real `ψ` (harmless: a symmetric extension exists and the conclusion is local at `π/2`); smoothness of `τ₀` is an input, as in the paper. |

### 6.3 The crossover is not a wall

| Reference | v3 line | Lean declaration(s) | Module | Caveat |
|---|---|---|---|---|
| `prop:not-a-wall` | 2115 | `K3Atoms.UniformSplitting.prod_gap`, `K3Atoms.UniformSplitting.SplitModel.uniform_splitting` | K3Atoms.UniformSplitting | `uniform_splitting`: The stable spectrum (the stable objects are the shifts of the `E_i`, the first sentence of the tagged statements) is the input field `spectrum`; proved here is the split-sectoriality clause, given the spectrum. |
| l. 2139–2143 | 2139–2143 | `K3Atoms.PhaseAlignment.flicker_times`, `K3Atoms.PhaseAlignment.flicker_spacing`, `K3Atoms.PhaseAlignment.flicker_spacing_tendsto` | K3Atoms.PhaseAlignment | `flicker_times`: Exactly affine gap; a gap of bounded rate is `flicker_spacing`, the asymptotic spacing for `g′ → s` is `flicker_spacing_tendsto`.; `flicker_spacing`: `g` is an abstract differentiable gap; the bounds on `g′` are hypotheses.; `flicker_spacing_tendsto`: `g` is an abstract differentiable gap and the rate `g′ → s` is the hypothesis (the paper's "when `g_B` grows at the rate `s_f`"); that the paper's `g_B` has this rate is not formalised. |
| l. 2152–2154 | 2152–2154 | `K3Atoms.MirrorModels.clock_ratio` | K3Atoms.MirrorModels | `clock_ratio`: Leading order in `ε` (`ε > 0`); the `O(ε²)` term is not handled. |

## 7 The cubic fourfold: terminality, entry and protection

| Reference | v3 line | Lean declaration(s) | Module | Caveat |
|---|---|---|---|---|
| `eq:kuzSOD` | 2201 | `K3Atoms.KrzSelection.SelectionData.Kuz`, `K3Atoms.KrzSelection.SelectionData.KuzGluing` | K3Atoms.KrzSelection |  |
| l. 2211–2212 | 2211–2212 | `K3Atoms.Centroid.u`, `K3Atoms.Centroid.cube_eq_729_iff` | K3Atoms.Centroid |  |
| l. 2211–2218 | 2211–2218 | `K3Atoms.Centroid.charpoly_fourfold`, `K3Atoms.Centroid.hasEigenvalue_fourfold_iff` | K3Atoms.Centroid | `charpoly_fourfold`: Given the quantum-ring presentation quoted from [SS] (a definition here).; `hasEigenvalue_fourfold_iff`: Given the quantum-ring presentation quoted from [SS] (a definition here). |
| l. 2214–2220 | 2214–2220 | `K3Atoms.NaturalSOD.betti_sum` | K3Atoms.NaturalSOD |  |
| l. 2215–2220 | 2215–2220 | `K3Atoms.NaturalSOD.FourfoldData.finrank_ker_Lamb`, `K3Atoms.NaturalSOD.FourfoldData.ker_L_eq` | K3Atoms.NaturalSOD |  |
| l. 2216–2218 | 2216–2218 | `K3Atoms.Centroid.f4` | K3Atoms.Centroid |  |
| l. 2217–2220 | 2217–2220 | `K3Atoms.Centroid.fourfold_jordan_zero` | K3Atoms.Centroid |  |

### 7.1 Terminality of the coarse regions

| Reference | v3 line | Lean declaration(s) | Module | Caveat |
|---|---|---|---|---|
| `lem:CY-indec` | 2245 | `K3Atoms.CYIndec.SerreCat`, `K3Atoms.CYIndec.cy_indec` | K3Atoms.CYIndec |  |
| l. 2254–2255 | 2254–2255 | `K3Atoms.CYIndec.SOD` | K3Atoms.CYIndec |  |
| l. 2256–2262 | 2256–2262 | `K3Atoms.CYIndec.SOD.orthogonal` | K3Atoms.CYIndec |  |
| l. 2262–2266 | 2262–2266 | `K3Atoms.CYIndec.HH0Data` | K3Atoms.CYIndec |  |
| l. 2265–2266 | 2265–2266 | `K3Atoms.CYIndec.subsingleton_of_ringEquiv` | K3Atoms.CYIndec |  |

### 7.2 Entry and protection along glued quantum paths

| Reference | v3 line | Lean declaration(s) | Module | Caveat |
|---|---|---|---|---|
| `eq:degenerate` | 2344 | `K3Atoms.Centroid.degenerate_iff` | K3Atoms.Centroid |  |
| `eq:krz-path` | 2353 | `K3Atoms.MirrorModels.heartShift` | K3Atoms.MirrorModels |  |
| l. 2361–2364 | 2361–2364 | `K3Atoms.MirrorModels.heartShift`, `K3Atoms.MirrorModels.heartShift_spec`, `K3Atoms.MirrorModels.heartShift_unique` | K3Atoms.MirrorModels |  |
| l. 2365–2370 | 2365–2370 | `K3Atoms.RotationSymmetry.GradedData.Z` | K3Atoms.RotationSymmetry |  |
| l. 2368–2370 | 2368–2370 | `K3Atoms.RotationSymmetry.GradedData.Phi` | K3Atoms.RotationSymmetry |  |
| l. 2373 | 2373 | `K3Atoms.NaturalSOD.slope` | K3Atoms.NaturalSOD |  |
| `lem:z3-symmetry` | 2399 | `K3Atoms.RotationSymmetry.GradedData`, `K3Atoms.RotationSymmetry.GradedData.Phi_rotate`, `K3Atoms.RotationSymmetry.GradedData.Phi_rotate_apply`, `K3Atoms.RotationSymmetry.GradedData.Z_rotate`, `K3Atoms.RotationSymmetry.GradedData.Z_rotate_twist`, `K3Atoms.RotationSymmetry.GradedData.Z_eq_zero_of_perp` | K3Atoms.RotationSymmetry | `Phi_rotate_apply`: The grading of the small quantum product at `τ = 0` enters as the selection rule `T_sel` of `GradedData` (a hypothesis); `S(z)` is the formal `tsum`, convergence is not used.; `Z_rotate`: The grading of the small quantum product at `τ = 0` enters as the selection rule `T_sel` of `GradedData` (a hypothesis); `S(z)` is the formal `tsum`, convergence is not used.; `Z_eq_zero_of_perp`: `hdeg` and `hh` (`H^•_amb(Y)^⊥ = H^n_prim(Y)`, killed by `h ∪`, for a smooth cubic) and `hJ` (`J(−z) = S(z)^* 1`, and `J = I ∈ H^•_amb(Y)` by Givental's mirror theorem since `r ≥ 2`) are hypotheses; the reduction `z^{−μ} z^ρ α = α` and the vanishing are proved. |
| l. 2401–2402 | 2401–2402 | `K3Atoms.RotationSymmetry.GradedData.rot` | K3Atoms.RotationSymmetry |  |
| l. 2402–2403 | 2402–2403 | `K3Atoms.RotationSymmetry.GradedData.iota`, `K3Atoms.RotationSymmetry.GradedData.iotaInv` | K3Atoms.RotationSymmetry |  |
| l. 2403–2407 | 2403–2407 | `K3Atoms.RotationSymmetry.GradedData.Phi_rotate_apply` | K3Atoms.RotationSymmetry | `Phi_rotate_apply`: The grading of the small quantum product at `τ = 0` enters as the selection rule `T_sel` of `GradedData` (a hypothesis); `S(z)` is the formal `tsum`, convergence is not used. |
| l. 2406 | 2406 | `K3Atoms.RotationSymmetry.GradedData.zetaHalfN` | K3Atoms.RotationSymmetry |  |
| l. 2406–2407 | 2406–2407 | `K3Atoms.RotationSymmetry.GradedData.Phi_rotate` | K3Atoms.RotationSymmetry |  |
| l. 2409 | 2409 | `K3Atoms.RotationSymmetry.GradedData.Z_rotate` | K3Atoms.RotationSymmetry | `Z_rotate`: The grading of the small quantum product at `τ = 0` enters as the selection rule `T_sel` of `GradedData` (a hypothesis); `S(z)` is the formal `tsum`, convergence is not used. |
| l. 2411 | 2411 | `K3Atoms.RotationSymmetry.GradedData.Z_rotate_twist` | K3Atoms.RotationSymmetry |  |
| l. 2412 | 2412 | `K3Atoms.RotationSymmetry.GradedData.Z_eq_zero_of_perp` | K3Atoms.RotationSymmetry | `Z_eq_zero_of_perp`: `hdeg` and `hh` (`H^•_amb(Y)^⊥ = H^n_prim(Y)`, killed by `h ∪`, for a smooth cubic) and `hJ` (`J(−z) = S(z)^* 1`, and `J = I ∈ H^•_amb(Y)` by Givental's mirror theorem since `r ≥ 2`) are hypotheses; the reduction `z^{−μ} z^ρ α = α` and the vanishing are proved. |
| l. 2416 | 2416 | `K3Atoms.RotationSymmetry.GradedData.Phi` | K3Atoms.RotationSymmetry |  |
| l. 2416–2417 | 2416–2417 | `K3Atoms.RotationSymmetry.GradedData.S` | K3Atoms.RotationSymmetry |  |
| l. 2416–2418 | 2416–2418 | `K3Atoms.RotationSymmetry.GradedData.zmu`, `K3Atoms.RotationSymmetry.GradedData.zrho` | K3Atoms.RotationSymmetry |  |
| l. 2416–2421 | 2416–2421 | `K3Atoms.RotationSymmetry.GradedData` | K3Atoms.RotationSymmetry |  |
| l. 2419–2421 | 2419–2421 | `K3Atoms.RotationSymmetry.GradedData.S_rotate` | K3Atoms.RotationSymmetry |  |
| l. 2421–2424 | 2421–2424 | `K3Atoms.RotationSymmetry.GradedData.Phi_rotate` | K3Atoms.RotationSymmetry |  |
| l. 2422 | 2422 | `K3Atoms.RotationSymmetry.GradedData.zmu_rotate` | K3Atoms.RotationSymmetry |  |
| l. 2423 | 2423 | `K3Atoms.RotationSymmetry.GradedData.zrho_rotate` | K3Atoms.RotationSymmetry |  |
| l. 2424–2426 | 2424–2426 | `K3Atoms.RotationSymmetry.GradedData.Z_rotate` | K3Atoms.RotationSymmetry | `Z_rotate`: The grading of the small quantum product at `τ = 0` enters as the selection rule `T_sel` of `GradedData` (a hypothesis); `S(z)` is the formal `tsum`, convergence is not used. |
| l. 2425–2426 | 2425–2426 | `K3Atoms.RotationSymmetry.GradedData.integ_iotaInv` | K3Atoms.RotationSymmetry |  |
| l. 2426–2427 | 2426–2427 | `K3Atoms.RotationSymmetry.GradedData.Z_rotate_twist` | K3Atoms.RotationSymmetry |  |
| l. 2427–2433 | 2427–2433 | `K3Atoms.RotationSymmetry.GradedData.Z_eq_zero_of_perp` | K3Atoms.RotationSymmetry | `Z_eq_zero_of_perp`: `hdeg` and `hh` (`H^•_amb(Y)^⊥ = H^n_prim(Y)`, killed by `h ∪`, for a smooth cubic) and `hJ` (`J(−z) = S(z)^* 1`, and `J = I ∈ H^•_amb(Y)` by Givental's mirror theorem since `r ≥ 2`) are hypotheses; the reduction `z^{−μ} z^ρ α = α` and the vanishing are proved. |
| l. 2436–2443 | 2436–2443 | `K3Atoms.NaturalSOD.SectorData` | K3Atoms.NaturalSOD | `SectorData`: part (1) and the orthogonality `[α,β) = 0` for `c_u > c_{u'}` (asymptotic analysis) are hypotheses, not proved. |
| `prop:natural-sod` | 2490 | `K3Atoms.NaturalSOD.FourfoldData`, `K3Atoms.NaturalSOD.slopes`, `K3Atoms.NaturalSOD.SectorData`, `K3Atoms.NaturalSOD.natural_sod_two` | K3Atoms.NaturalSOD | `FourfoldData`: HRR `[Γ̂Ch E, Γ̂Ch F) = χ(E,F)`, Serre duality, `Ku(X) ⊂ ⟨O,O(1),O(2)⟩^⊥` and the ambient/primitive orthogonality are hypotheses (cited), not proved.; `SectorData`: part (1) and the orthogonality `[α,β) = 0` for `c_u > c_{u'}` (asymptotic analysis) are hypotheses, not proved.; `natural_sod_two`: from the hypotheses of `FourfoldData` (HRR, Serre duality) and `SectorData` (part (1), `dim 𝒜₀ = 24`, asymptotic orthogonality); the slope inequalities are proved (`slopes`). |
| l. 2497–2500 | 2497–2500 | `K3Atoms.NaturalSOD.natural_sod_two` | K3Atoms.NaturalSOD | `natural_sod_two`: from the hypotheses of `FourfoldData` (HRR, Serre duality) and `SectorData` (part (1), `dim 𝒜₀ = 24`, asymptotic orthogonality); the slope inequalities are proved (`slopes`). |
| l. 2504 | 2504 | `K3Atoms.NaturalSOD.slopes` | K3Atoms.NaturalSOD |  |
| l. 2504–2513 | 2504–2513 | `K3Atoms.NaturalSOD.FourfoldData.order_semiorth` | K3Atoms.NaturalSOD |  |
| l. 2568–2576 | 2568–2576 | `K3Atoms.NaturalSOD.SectorData`, `K3Atoms.NaturalSOD.natural_sod_two` | K3Atoms.NaturalSOD | `SectorData`: part (1) and the orthogonality `[α,β) = 0` for `c_u > c_{u'}` (asymptotic analysis) are hypotheses, not proved.; `natural_sod_two`: from the hypotheses of `FourfoldData` (HRR, Serre duality) and `SectorData` (part (1), `dim 𝒜₀ = 24`, asymptotic orthogonality); the slope inequalities are proved (`slopes`). |
| l. 2576–2588 | 2576–2588 | `K3Atoms.NaturalSOD.natural_sod_two` | K3Atoms.NaturalSOD | `natural_sod_two`: from the hypotheses of `FourfoldData` (HRR, Serre duality) and `SectorData` (part (1), `dim 𝒜₀ = 24`, asymptotic orthogonality); the slope inequalities are proved (`slopes`). |
| l. 2580–2584 | 2580–2584 | `K3Atoms.CubicKTheory.triangular`, `K3Atoms.NaturalSOD.FourfoldData.L_values`, `K3Atoms.NaturalSOD.FourfoldData.L_surjective` | K3Atoms.CubicKTheory, K3Atoms.NaturalSOD |  |
| l. 2583–2584 | 2583–2584 | `K3Atoms.CubicKTheory.chi4_O_table` | K3Atoms.CubicKTheory |  |
| l. 2584–2585 | 2584–2585 | `K3Atoms.NaturalSOD.FourfoldData.finrank_ker_L` | K3Atoms.NaturalSOD |  |
| l. 2585–2587 | 2585–2587 | `K3Atoms.NaturalSOD.FourfoldData.ku_mem_ker` | K3Atoms.NaturalSOD |  |
| l. 2586–2587 | 2586–2587 | `K3Atoms.CubicKTheory.serre4`, `K3Atoms.NaturalSOD.FourfoldData.serre_O_neg_one` | K3Atoms.CubicKTheory, K3Atoms.NaturalSOD |  |
| l. 2590 | 2590 | `K3Atoms.NaturalSOD.slope_9z` | K3Atoms.NaturalSOD |  |
| l. 2590–2592 | 2590–2592 | `K3Atoms.NaturalSOD.slopes` | K3Atoms.NaturalSOD |  |
| l. 2591 | 2591 | `K3Atoms.NaturalSOD.slope_9` | K3Atoms.NaturalSOD |  |
| l. 2591–2592 | 2591–2592 | `K3Atoms.NaturalSOD.slope_9z2`, `K3Atoms.NaturalSOD.slope_9_lt_9z2_iff` | K3Atoms.NaturalSOD |  |
| l. 2593–2594 | 2593–2594 | `K3Atoms.NaturalSOD.FourfoldData.serre_O_two` | K3Atoms.NaturalSOD |  |
| `lem:zero-sector` | 2631 | `K3Atoms.CubicKTheory.xi1`, `K3Atoms.CubicKTheory.xi2`, `K3Atoms.CubicKTheory.xi_mem`, `K3Atoms.CubicKTheory.xi_span` | K3Atoms.CubicKTheory |  |
| l. 2658–2661 | 2658–2661 | `K3Atoms.CubicKTheory.xi1`, `K3Atoms.CubicKTheory.xi2`, `K3Atoms.CubicKTheory.xi_mem`, `K3Atoms.CubicKTheory.xi_span` | K3Atoms.CubicKTheory |  |
| l. 2741–2743 | 2741–2743 | `K3Atoms.CubicKTheory.chi_A2` | K3Atoms.CubicKTheory |  |
| l. 2743–2744 | 2743–2744 | `K3Atoms.CubicKTheory.gram_xi`, `K3Atoms.CubicKTheory.gram_xi_det` | K3Atoms.CubicKTheory |  |
| l. 2747–2748 | 2747–2748 | `K3Atoms.CubicKTheory.Psi4`, `K3Atoms.CubicKTheory.Psi3` | K3Atoms.CubicKTheory |  |
| l. 2758–2759 | 2758–2759 | `K3Atoms.CubicKTheory.Psi4_lam1`, `K3Atoms.CubicKTheory.Psi4_lam2` | K3Atoms.CubicKTheory |  |
| l. 2758–2760 | 2758–2760 | `K3Atoms.CubicKTheory.Psi3_xi1`, `K3Atoms.CubicKTheory.Psi3_xi2` | K3Atoms.CubicKTheory |  |
| l. 2764–2770 | 2764–2770 | `K3Atoms.CubicKTheory.orient_A2` | K3Atoms.CubicKTheory |  |
| l. 2768–2769 | 2768–2769 | `K3Atoms.CubicKTheory.charge_PL` | K3Atoms.CubicKTheory |  |
| l. 2770–2772 | 2770–2772 | `K3Atoms.G3Inequalities.orient_xi` | K3Atoms.G3Inequalities |  |
| l. 2771–2772 | 2771–2772 | `K3Atoms.G3Inequalities.ZFP` | K3Atoms.G3Inequalities |  |
| `prop:twisted-path` | 2793 | `K3Atoms.ExtExceptional.twisted_extExceptional` | K3Atoms.ExtExceptional |  |
| `eq:nu-phases` | 2836 | `K3Atoms.ExtExceptional.twisted_shifts` | K3Atoms.ExtExceptional |  |
| l. 2915–2916 | 2915–2916 | `K3Atoms.ExtExceptional.twisted_rho_exists` | K3Atoms.ExtExceptional |  |
| l. 2934–2940 | 2934–2940 | `K3Atoms.ExtExceptional.twisted_shifts`, `K3Atoms.ExtExceptional.twisted_shifts_of_deriv` | K3Atoms.ExtExceptional |  |
| l. 2940–2941 | 2940–2941 | `K3Atoms.ExtExceptional.homO3` | K3Atoms.ExtExceptional |  |
| l. 2940–2943 | 2940–2943 | `K3Atoms.ExtExceptional.twisted_extExceptional` | K3Atoms.ExtExceptional |  |
| l. 2953–2956 | 2953–2956 | `K3Atoms.ExtExceptional.homLeZero_shift` | K3Atoms.ExtExceptional |  |
| l. 3007–3008 | 3007–3008 | `K3Atoms.QcPerturb.Gluing` | K3Atoms.QcPerturb |  |
| `lem:qc-perturb` | 3010 | `K3Atoms.QcPerturb.edist_slicing_vadd`, `K3Atoms.QcPerturb.Gluing`, `K3Atoms.QcPerturb.Gluing.path`, `K3Atoms.QcPerturb.Gluing.HLJRPath`, `K3Atoms.QcPerturb.Gluing.QcPerturbData`, `K3Atoms.QcPerturb.Gluing.QcPerturbData.eventually_edist_eq`, `K3Atoms.QcPerturb.Gluing.QcPerturbData.tendsto_edist`, `K3Atoms.QcPerturb.Gluing.QcPerturbData.tendsto_logMass_sub`, `K3Atoms.QcPerturb.Gluing.QcPerturbData.close`, `K3Atoms.QcPerturb.Gluing.QcPerturbData.qc_perturb`, `K3Atoms.QuasiConvergence.Profile.LimitSemistable`, `K3Atoms.QuasiConvergence.Profile.IsLimitHN`, `K3Atoms.QuasiConvergence.Profile.MassCondition`, `K3Atoms.QuasiConvergence.Profile.QuasiConvergent`, `K3Atoms.QuasiConvergence.Profile.PrecI`, `K3Atoms.QuasiConvergence.Profile.Prec`, `K3Atoms.QuasiConvergence.Profile.component`, `K3Atoms.QuasiConvergence.Profile.InducesSOD`, `K3Atoms.QuasiConvergence.Profile.Close`, `K3Atoms.QuasiConvergence.limitSemistable_iff_of_phi`, `K3Atoms.QuasiConvergence.Profile.Close.limitSemistable_iff`, `K3Atoms.QuasiConvergence.Profile.Close.isLimitHN_iff`, `K3Atoms.QuasiConvergence.Profile.Close.precI_iff`, `K3Atoms.QuasiConvergence.Profile.Close.prec_iff`, `K3Atoms.QuasiConvergence.Profile.Close.quasiConvergent_iff`, `K3Atoms.QuasiConvergence.Profile.Close.component_eq`, `K3Atoms.QuasiConvergence.Profile.Close.inducesSOD_iff`, `K3Atoms.QuasiConvergence.ofPath`, `K3Atoms.QuasiConvergence.tendsto_phiPlus_sub_of_edist`, `K3Atoms.QuasiConvergence.tendsto_phiMinus_sub_of_edist`, `K3Atoms.QuasiConvergence.tendsto_logMass_sub_log_norm_Z` | K3Atoms.QcPerturb, K3Atoms.QuasiConvergence | `qc_perturb`: Model on Tau Ceti stability conditions; the gluing map with [HLJR, Lemma 3.8] and the conclusions of [HLJR, Thm 3.15] are hypotheses (`Gluing`, `HLJRPath`); SODs are modelled as the data of [HLJR, Prop. 2.21] (`InducesSOD`); `φ⁺` stands for HLJR's average phase (`close_withPhase`). |
| l. 3018–3020 | 3018–3020 | `K3Atoms.QuasiConvergence.Profile.InducesSOD` | K3Atoms.QuasiConvergence |  |
| l. 3023–3026 | 3023–3026 | `K3Atoms.QcPerturb.Gluing.HLJRPath` | K3Atoms.QcPerturb |  |
| l. 3026–3027 | 3026–3027 | `K3Atoms.QcPerturb.edist_slicing_vadd` | K3Atoms.QcPerturb |  |
| l. 3026–3030 | 3026–3030 | `K3Atoms.QcPerturb.Gluing` | K3Atoms.QcPerturb |  |
| l. 3028–3030 | 3028–3030 | `K3Atoms.QcPerturb.Gluing.QcPerturbData.eventually_edist_eq` | K3Atoms.QcPerturb |  |
| l. 3029–3030 | 3029–3030 | `K3Atoms.QcPerturb.Gluing.QcPerturbData.tendsto_edist` | K3Atoms.QcPerturb |  |
| l. 3031–3032 | 3031–3032 | `K3Atoms.QuasiConvergence.Profile.Close`, `K3Atoms.QuasiConvergence.tendsto_phiPlus_sub_of_edist`, `K3Atoms.QuasiConvergence.tendsto_phiMinus_sub_of_edist` | K3Atoms.QuasiConvergence |  |
| l. 3031–3041 | 3031–3041 | `K3Atoms.QcPerturb.Gluing.QcPerturbData.close` | K3Atoms.QcPerturb |  |
| l. 3031–3042 | 3031–3042 | `K3Atoms.QuasiConvergence.Profile.Close.quasiConvergent_iff` | K3Atoms.QuasiConvergence |  |
| l. 3032–3033 | 3032–3033 | `K3Atoms.QuasiConvergence.Profile.LimitSemistable`, `K3Atoms.QuasiConvergence.limitSemistable_iff_of_phi`, `K3Atoms.QuasiConvergence.Profile.Close.limitSemistable_iff` | K3Atoms.QuasiConvergence |  |
| l. 3033–3034 | 3033–3034 | `K3Atoms.QuasiConvergence.Profile.IsLimitHN`, `K3Atoms.QuasiConvergence.Profile.Close.isLimitHN_iff` | K3Atoms.QuasiConvergence |  |
| l. 3034–3035 | 3034–3035 | `K3Atoms.QuasiConvergence.Profile.PrecI`, `K3Atoms.QuasiConvergence.Profile.Close.precI_iff` | K3Atoms.QuasiConvergence |  |
| l. 3036–3038 | 3036–3038 | `K3Atoms.QcPerturb.Gluing.HLJRPath` | K3Atoms.QcPerturb |  |
| l. 3036–3041 | 3036–3041 | `K3Atoms.QcPerturb.Gluing.QcPerturbData.tendsto_logMass_sub` | K3Atoms.QcPerturb |  |
| l. 3039–3041 | 3039–3041 | `K3Atoms.QuasiConvergence.tendsto_logMass_sub_log_norm_Z` | K3Atoms.QuasiConvergence |  |
| l. 3041–3042 | 3041–3042 | `K3Atoms.QuasiConvergence.Profile.MassCondition` | K3Atoms.QuasiConvergence |  |
| l. 3042–3043 | 3042–3043 | `K3Atoms.QuasiConvergence.Profile.Prec`, `K3Atoms.QuasiConvergence.Profile.Close.prec_iff` | K3Atoms.QuasiConvergence |  |
| l. 3043–3046 | 3043–3046 | `K3Atoms.QuasiConvergence.Profile.component`, `K3Atoms.QuasiConvergence.Profile.Close.component_eq`, `K3Atoms.QuasiConvergence.Profile.Close.inducesSOD_iff` | K3Atoms.QuasiConvergence |  |
| l. 3045–3046 | 3045–3046 | `K3Atoms.QcPerturb.Gluing.HLJRPath` | K3Atoms.QcPerturb |  |
| `prop:natural-tail` | 3049 | `K3Atoms.Gluing.EntryEnv.OrthHypLe`, `K3Atoms.Gluing.EntryEnv.entry_criterion_le`, `K3Atoms.Gluing.entry_orthLe_eventually`, `K3Atoms.NaturalTail.phase_bounded_of_exp`, `K3Atoms.NaturalTail.phase_linear_simple_asym`, `K3Atoms.NaturalTail.atomPath`, `K3Atoms.NaturalTail.atomPath_phiPlus`, `K3Atoms.NaturalTail.atomPath_phiMinus`, `K3Atoms.NaturalTail.atomPath_phi_bounded`, `K3Atoms.NaturalTail.GapsExceed`, `K3Atoms.NaturalTail.gaps_tendsto`, `K3Atoms.NaturalTail.gaps_eventually`, `K3Atoms.NaturalTail.fourfold_rates`, `K3Atoms.NaturalTail.threefold_rates`, `K3Atoms.NaturalTail.natural_tail_entry`, `K3Atoms.NaturalTail.natural_tail_orthLe`, `K3Atoms.NaturalTail.natural_tail_gluable`, `K3Atoms.NaturalTail.natural_tail_qc`, `K3Atoms.NaturalTail.fourfold_directions`, `K3Atoms.NaturalTail.threefold_directions` | K3Atoms.Gluing, K3Atoms.NaturalTail | `natural_tail_entry`: Model on Tau Ceti stability conditions; the exceptional phase rates are the hypothesis `hφ` (from `phase_linear_simple_asym` and eq. `eq:simple-asym`), and `τ₀`, `h̃` are parameters (BLMS, Lemma `lem:zero-sector`).; `natural_tail_qc`: Model on Tau Ceti stability conditions; the gluing map, [HLJR, Lemma 3.8] and the conclusions of [HLJR, Thm 3.15] are hypotheses (`K3Atoms.QcPerturb.Gluing`, `HLJRPath`), as is the continuity of the glued path ([CP, Thm 4.3]); the continuity of `g ↦ g • σᵢ` (the action of Bridgeland, Lemma 8.2) is proved (`K3Atoms.TauCeti.GL2PlusAction`). `zᵢ` is in Tau Ceti's parametrization `l = i z/π`. |
| l. 3096–3099 | 3096–3099 | `K3Atoms.NaturalTail.atomPath_phiPlus`, `K3Atoms.NaturalTail.atomPath_phiMinus` | K3Atoms.NaturalTail |  |
| l. 3099–3101 | 3099–3101 | `K3Atoms.NaturalTail.atomPath_phi_bounded` | K3Atoms.NaturalTail |  |
| l. 3105–3110 | 3105–3110 | `K3Atoms.NaturalTail.phase_bounded_of_exp`, `K3Atoms.NaturalTail.phase_linear_simple_asym` | K3Atoms.NaturalTail |  |
| l. 3115–3123 | 3115–3123 | `K3Atoms.NaturalTail.fourfold_rates` | K3Atoms.NaturalTail |  |
| l. 3115–3125 | 3115–3125 | `K3Atoms.NaturalTail.GapsExceed`, `K3Atoms.NaturalTail.gaps_tendsto` | K3Atoms.NaturalTail |  |
| l. 3123–3125 | 3123–3125 | `K3Atoms.NaturalTail.gaps_eventually` | K3Atoms.NaturalTail |  |
| l. 3127–3141 | 3127–3141 | `K3Atoms.Gluing.EntryEnv.OrthHypLe`, `K3Atoms.Gluing.EntryEnv.entry_criterion_le`, `K3Atoms.Gluing.entry_orthLe_eventually`, `K3Atoms.NaturalTail.natural_tail_orthLe` | K3Atoms.Gluing, K3Atoms.NaturalTail |  |
| l. 3149–3151 | 3149–3151 | `K3Atoms.NaturalTail.natural_tail_gluable` | K3Atoms.NaturalTail |  |
| l. 3164–3178 | 3164–3178 | `K3Atoms.NaturalTail.natural_tail_qc` | K3Atoms.NaturalTail | `natural_tail_qc`: Model on Tau Ceti stability conditions; the gluing map, [HLJR, Lemma 3.8] and the conclusions of [HLJR, Thm 3.15] are hypotheses (`K3Atoms.QcPerturb.Gluing`, `HLJRPath`), as is the continuity of the glued path ([CP, Thm 4.3]); the continuity of `g ↦ g • σᵢ` (the action of Bridgeland, Lemma 8.2) is proved (`K3Atoms.TauCeti.GL2PlusAction`). `zᵢ` is in Tau Ceti's parametrization `l = i z/π`. |
| l. 3171–3177 | 3171–3177 | `K3Atoms.NaturalTail.fourfold_directions` | K3Atoms.NaturalTail |  |
| l. 3180–3189 | 3180–3189 | `K3Atoms.NaturalTail.threefold_rates`, `K3Atoms.NaturalTail.threefold_directions` | K3Atoms.NaturalTail |  |
| `thm:entry` | 3192 | `K3Atoms.Gluing.entry_eventually`, `K3Atoms.Gluing.entry_eventually_linear`, `K3Atoms.Gluing.entry_orth_eventually`, `K3Atoms.Gluing.entry_decomp_eventually`, `K3Atoms.Gluing.entry_decomp_eventually_of_glue`, `K3Atoms.SectorialityLemma.entry_splitSectorial_eventually` | K3Atoms.Gluing, K3Atoms.SectorialityLemma | `entry_eventually_linear`: The `O(1)` bounds are required for all real `t`, not only as `t → ∞` (stronger than needed; harmless after changing the functions for small `t`). |
| l. 3217–3223 | 3217–3223 | `K3Atoms.Gluing.entry_eventually_linear` | K3Atoms.Gluing | `entry_eventually_linear`: The `O(1)` bounds are required for all real `t`, not only as `t → ∞` (stronger than needed; harmless after changing the functions for small `t`). |
| l. 3262–3268 | 3262–3268 | `K3Atoms.Gluing.entry_eventually` | K3Atoms.Gluing |  |

### 7.3 The cubic threefold

| Reference | v3 line | Lean declaration(s) | Module | Caveat |
|---|---|---|---|---|
| l. 3326–3329 | 3326–3329 | `K3Atoms.Centroid.f3`, `K3Atoms.Centroid.charpoly_threefold`, `K3Atoms.Centroid.hasEigenvalue_threefold_iff` | K3Atoms.Centroid | `charpoly_threefold`: Given the quantum-ring presentation quoted from [SS] (a definition here).; `hasEigenvalue_threefold_iff`: Given the quantum-ring presentation quoted from [SS] (a definition here). |
| l. 3327–3328 | 3327–3328 | `K3Atoms.Centroid.T_eq` | K3Atoms.Centroid |  |
| `lem:centroid` | 3340 | `K3Atoms.Centroid.u`, `K3Atoms.Centroid.slope`, `K3Atoms.Centroid.centroid_sum`, `K3Atoms.Centroid.slope_sum`, `K3Atoms.Centroid.centroid_strict`, `K3Atoms.Centroid.centroid_interior`, `K3Atoms.Centroid.threefold_slopes`, `K3Atoms.KrzSelection.atom_interior_of_centroid` | K3Atoms.Centroid, K3Atoms.KrzSelection |  |
| `prop:krz-selection` | 3366 | `K3Atoms.KrzSelection.strictMono_hit_zero`, `K3Atoms.KrzSelection.SelectionData`, `K3Atoms.KrzSelection.SelectionData.not_geometric`, `K3Atoms.KrzSelection.SelectionData.Kuz`, `K3Atoms.KrzSelection.SelectionData.KuzGluing`, `K3Atoms.KrzSelection.SelectionData.KuzGlued`, `K3Atoms.KrzSelection.SelectionData.not_kuzGluedConseq`, `K3Atoms.KrzSelection.SelectionData.not_kuzGlued`, `K3Atoms.KrzSelection.krz_selection_fourfold`, `K3Atoms.KrzSelection.krz_selection_threefold` | K3Atoms.KrzSelection |  |
| l. 3388–3390 | 3388–3390 | `K3Atoms.KrzSelection.sel_of_orth` | K3Atoms.KrzSelection |  |
| l. 3390–3398 | 3390–3398 | `K3Atoms.KrzSelection.SelectionData.Points`, `K3Atoms.KrzSelection.SelectionData.not_geometric` | K3Atoms.KrzSelection |  |
| l. 3400–3411 | 3400–3411 | `K3Atoms.KrzSelection.SelectionData.KuzGluedConseq` | K3Atoms.KrzSelection |  |
| l. 3400–3418 | 3400–3418 | `K3Atoms.KrzSelection.SelectionData.not_kuzGluedConseq` | K3Atoms.KrzSelection |  |
| l. 3404–3408 | 3404–3408 | `K3Atoms.KrzSelection.strictMono_hit_zero` | K3Atoms.KrzSelection |  |
| l. 3408–3411 | 3408–3411 | `K3Atoms.KrzSelection.SelectionData.KuzGlued.conseq` | K3Atoms.KrzSelection |  |
| l. 3409–3411 | 3409–3411 | `K3Atoms.Gluing.GluedHeart.ExactProj`, `K3Atoms.Gluing.GluedHeart.sub_mem_of_exactProj` | K3Atoms.Gluing |  |
| l. 3409–3412 | 3409–3412 | `K3Atoms.Gluing.GluedHeart.stableA_of_stableI`, `K3Atoms.Gluing.GluedHeart.stableA_iff_stableI_of_exactProj` | K3Atoms.Gluing |  |
| l. 3418–3420 | 3418–3420 | `K3Atoms.KrzSelection.ch_O3_not_mem_span` | K3Atoms.KrzSelection |  |
| l. 3420–3423 | 3420–3423 | `K3Atoms.KrzSelection.chi_Ku_diag`, `K3Atoms.KrzSelection.ku_no_exceptional_class`, `K3Atoms.KrzSelection.atom_no_exc_threefold` | K3Atoms.KrzSelection |  |
| l. 3422–3423 | 3422–3423 | `K3Atoms.KrzSelection.ch_O2_not_mem_span` | K3Atoms.KrzSelection |  |
| l. 3425–3430 | 3425–3430 | `K3Atoms.KrzSelection.atom_interior_of_centroid` | K3Atoms.KrzSelection |  |
| `lem:serre-rotation` | 3488 | `K3Atoms.Gluing.SerreRotation`, `K3Atoms.Gluing.SerreRotation.gluing_condition`, `K3Atoms.Reduction.GluedAt`, `K3Atoms.Reduction.Glued`, `K3Atoms.Reduction.glued_vadd_iff`, `K3Atoms.Reduction.SerreRotationData`, `K3Atoms.Reduction.SerreRotationData.hom_neg`, `K3Atoms.Reduction.SerreRotationData.toSerreRotation`, `K3Atoms.Reduction.SerreRotationData.gluing_condition`, `K3Atoms.Reduction.serre_rotation` | K3Atoms.Gluing, K3Atoms.Reduction | `serre_rotation`: Model on Tau Ceti stability conditions; "glued" is the Collins–Polishchuk condition (G1)–(G2) (`GluedAt`); the inputs named in the printed proof, and the facts about `⟨S(E)⟩` that make it a factor of a glued heart, are the fields of `SerreRotationData`. |
| l. 3500–3511 | 3500–3511 | `K3Atoms.Gluing.SerreRotation`, `K3Atoms.Reduction.GluedAt`, `K3Atoms.Reduction.SerreRotationData`, `K3Atoms.Reduction.SerreRotationData.toSerreRotation` | K3Atoms.Gluing, K3Atoms.Reduction |  |
| l. 3505–3506 | 3505–3506 | `K3Atoms.Reduction.SerreRotationData.hom_neg` | K3Atoms.Reduction |  |
| l. 3505–3511 | 3505–3511 | `K3Atoms.Gluing.SerreRotation.gluing_condition`, `K3Atoms.Reduction.SerreRotationData.gluing_condition` | K3Atoms.Gluing, K3Atoms.Reduction |  |
| l. 3538–3543 | 3538–3543 | `K3Atoms.DualSlicing.Slicing`, `K3Atoms.DualSlicing.Duality` | K3Atoms.DualSlicing |  |
| l. 3539–3540 | 3539–3540 | `K3Atoms.DualSlicing.Slicing.mem_dual_iff` | K3Atoms.DualSlicing |  |
| l. 3539–3541 | 3539–3541 | `K3Atoms.DualSlicing.Slicing.dual` | K3Atoms.DualSlicing |  |
| l. 3541–3543 | 3541–3543 | `K3Atoms.DualSlicing.Slicing.dual_stable_iff`, `K3Atoms.DualSlicing.Slicing.dual_geometric` | K3Atoms.DualSlicing |  |
| l. 3558–3561 | 3558–3561 | `K3Atoms.DualSlicing.Slicing.dual_heart` | K3Atoms.DualSlicing |  |
| l. 3561–3562 | 3561–3562 | `K3Atoms.DualSlicing.Slicing.homLeZero_dual` | K3Atoms.DualSlicing |  |
| `cor:threefold-reduction` | 3576 | `K3Atoms.Reduction.Twist`, `K3Atoms.Reduction.threefold_reduction` | K3Atoms.Reduction | `threefold_reduction`: Model on Tau Ceti stability conditions (see `serre_rotation`); [CP, Thm 3.6], `S(𝒪(1)) ≅ 𝒪(−1)[3]`, the inputs of Lemma `lem:serre-rotation` and the twist (`Twist`) are hypotheses. The rotation is `ψ − 1 = φ + 2`. |
| l. 3595–3597 | 3595–3597 | `K3Atoms.Reduction.Twist` | K3Atoms.Reduction |  |
| `cor:fourfold-reduction` | 3605 | `K3Atoms.Reduction.Coarsening`, `K3Atoms.Reduction.CPCoarsening`, `K3Atoms.Reduction.fourfold_reduction` | K3Atoms.Reduction | `fourfold_reduction`: Model on Tau Ceti stability conditions (see `serre_rotation`); [CP, Thm 3.6], the Serre functor value and the inputs of Lemma `lem:serre-rotation` are hypotheses. The rotation is `ψ − 1 = φ + 3`, `φ` the phase of `𝒪(−1)`. |
| l. 3616–3623 | 3616–3623 | `K3Atoms.Reduction.CPCoarsening` | K3Atoms.Reduction |  |
| l. 3761–3769 | 3761–3769 | `K3Atoms.GluedGeometric.TwoBlock` | K3Atoms.GluedGeometric |  |
| l. 3769 | 3769 | `K3Atoms.GluedGeometric.TwoBlock.Z` | K3Atoms.GluedGeometric |  |
| `lem:glued-geometric` | 3771 | `K3Atoms.GluedGeometric.TwoBlock.Hyp`, `K3Atoms.GluedGeometric.TwoBlock.glued_geometric` | K3Atoms.GluedGeometric |  |
| l. 3790 | 3790 | `K3Atoms.GluedGeometric.TwoBlock.phase_between` | K3Atoms.GluedGeometric |  |
| `thm:G3` | 3802 | `K3Atoms.G3Inequalities.Region` | K3Atoms.G3Inequalities |  |
| l. 3806–3807 | 3806–3807 | `K3Atoms.G3Inequalities.Region` | K3Atoms.G3Inequalities |  |
| l. 3827–3830 | 3827–3830 | `K3Atoms.G3Inequalities.nu` | K3Atoms.G3Inequalities |  |
| l. 3832–3836 | 3832–3836 | `K3Atoms.G3Inequalities.nu_O_pos` | K3Atoms.G3Inequalities |  |
| l. 3833–3834 | 3833–3834 | `K3Atoms.G3Inequalities.nu_O` | K3Atoms.G3Inequalities |  |
| l. 3836–3837 | 3836–3837 | `K3Atoms.G3Inequalities.EOmega_eq`, `K3Atoms.G3Inequalities.EOmega_data` | K3Atoms.G3Inequalities | `EOmega_data`: Arithmetic on the values `(4, −1, −1/2)` as written (not derived from `EOmega_eq`). |
| l. 3838–3842 | 3838–3842 | `K3Atoms.G3Inequalities.mu_sub_le` | K3Atoms.G3Inequalities | `mu_sub_le`: `c₁(J) < 0` is a hypothesis; that `c₁(J) ≥ 0` is impossible (Bott vanishing for `Ω^j_{ℙ⁴}(j)\|_Y` and the restriction sequence) is a cited input, not formalised. |
| l. 3843–3844 | 3843–3844 | `K3Atoms.G3Inequalities.nu_E`, `K3Atoms.G3Inequalities.nu_E_neg` | K3Atoms.G3Inequalities |  |
| l. 3852–3854 | 3852–3854 | `K3Atoms.G3Inequalities.mu_F_le` | K3Atoms.G3Inequalities |  |
| l. 3855–3857 | 3855–3857 | `K3Atoms.G3Inequalities.ms20_bound` | K3Atoms.G3Inequalities |  |
| l. 3859–3861 | 3859–3861 | `K3Atoms.G3Inequalities.centre`, `K3Atoms.G3Inequalities.wall_centre` | K3Atoms.G3Inequalities |  |
| l. 3859–3862 | 3859–3862 | `K3Atoms.G3Inequalities.wall_on_circle` | K3Atoms.G3Inequalities |  |
| l. 3862–3863 | 3862–3863 | `K3Atoms.G3Inequalities.wall_radius` | K3Atoms.G3Inequalities |  |
| l. 3878–3881 | 3878–3881 | `K3Atoms.G3Inequalities.pos_quadratic`, `K3Atoms.G3Inequalities.ZFP_injective` | K3Atoms.G3Inequalities |  |
| l. 3886–3888 | 3886–3888 | `K3Atoms.G3Inequalities.Ky_data` | K3Atoms.G3Inequalities |  |
| l. 3889–3890 | 3889–3890 | `K3Atoms.G3Inequalities.ZFP`, `K3Atoms.G3Inequalities.imZ_Ky1` | K3Atoms.G3Inequalities |  |
| l. 3889–3892 | 3889–3892 | `K3Atoms.G3Inequalities.imZ_Ky1_pos` | K3Atoms.G3Inequalities |  |
| l. 3931–3934 | 3931–3934 | `K3Atoms.CubicKTheory.iotaO` | K3Atoms.CubicKTheory |  |
| l. 3974 | 3974 | `K3Atoms.CubicKTheory.chi_FL_O` | K3Atoms.CubicKTheory |  |
| l. 3976–3978 | 3976–3978 | `K3Atoms.CubicKTheory.charge_PL` | K3Atoms.CubicKTheory |  |

## 8 The coupled case: $A_2$, the deformed cubic oscillator, and Painlev\'e I

### 8.1 The $A_2$ BPS structure and its chambers

| Reference | v3 line | Lean declaration(s) | Module | Caveat |
|---|---|---|---|---|
| l. 4097–4098 | 4097–4098 | `K3Atoms.DetJumps.Γ`, `K3Atoms.Pentagon.pair` | K3Atoms.ConjJumps, K3Atoms.Pentagon |  |
| l. 4120 | 4120 | `K3Atoms.QuantumPeriods.cubic` | K3Atoms.QuantumPeriods |  |
| l. 4129 | 4129 | `K3Atoms.QuantumPeriods.disc` | K3Atoms.QuantumPeriods |  |
| l. 4140–4142 | 4140–4142 | `K3Atoms.DetJumps.omegaTwo` | K3Atoms.ConjJumps |  |
| l. 4143–4144 | 4143–4144 | `K3Atoms.DetJumps.omegaThree` | K3Atoms.ConjJumps |  |
| l. 4147–4152 | 4147–4152 | `K3Atoms.Pentagon.xv` | K3Atoms.Pentagon |  |
| `eq:pentagon` | 4153 | `K3Atoms.DetJumps.pentagon_factors`, `K3Atoms.Pentagon.pentagon`, `K3Atoms.Pentagon.pentagon_generic` | K3Atoms.ConjJumps, K3Atoms.Pentagon |  |
| `eq:beta-period` | 4171 | `K3Atoms.StripContour.beta_eq` | K3Atoms.StripContour |  |

### 8.3 The Bridgeland--Masoero deformation

| Reference | v3 line | Lean declaration(s) | Module | Caveat |
|---|---|---|---|---|
| `eq:jump` | 4223 | `K3Atoms.DetJumps.xv_U`, `K3Atoms.DetJumps.conj_jump_eq_U`, `K3Atoms.Pentagon.U` | K3Atoms.ConjJumps, K3Atoms.Pentagon |  |
| `lem:apparent` | 4257 | `K3Atoms.WKBAlgebra.apparent_obstruction`, `K3Atoms.WKBAlgebra.apparent_iff` | K3Atoms.WKBAlgebra |  |
| `eq:PIflow` | 4298 | `K3Atoms.WKBAlgebra.PIflow_conserved`, `K3Atoms.WKBAlgebra.PIflow_second_order` | K3Atoms.WKBAlgebra |  |
| l. 4303–4304 | 4303–4304 | `K3Atoms.WKBAlgebra.PIflow_conserved` | K3Atoms.WKBAlgebra |  |
| l. 4304–4306 | 4304–4306 | `K3Atoms.WKBAlgebra.PIflow_second_order` | K3Atoms.WKBAlgebra |  |

## 9 The determinant line at $A_2$: corrections, divisor, and normalisation

| Reference | v3 line | Lean declaration(s) | Module | Caveat |
|---|---|---|---|---|
| l. 4534–4544 | 4534–4544 | `K3Atoms.HWKB.HypWKB`, `K3Atoms.HWKB.WKBData` | K3Atoms.HWKB, K3Atoms.HWKBVoros | `HypWKB`: Builds in `\|W[ψ₋, ψ₊]\| = 2` and the step-(ii) identification (beyond v3's (H_WKB) wording; v3's description of the checks does list them).; `WKBData`: as for `HypWKB` (builds in `\|W[ψ₋, ψ₊]\| = 2` and the step-(ii) identification). |
| l. 4548–4551 | 4548–4551 | `K3Atoms.HWKB.WKBLead.logD_lead`, `K3Atoms.HWKB.HypWKB.logD_expansion` | K3Atoms.HWKBConsequences |  |

### 9.1 Quantum periods and the first $\hb$-correction

| Reference | v3 line | Lean declaration(s) | Module | Caveat |
|---|---|---|---|---|
| l. 4560–4562 | 4560–4562 | `K3Atoms.QuantumPeriods.wkb_riccati_0`, `K3Atoms.QuantumPeriods.wkb_riccati_1` | K3Atoms.QuantumPeriods |  |
| l. 4560–4566 | 4560–4566 | `K3Atoms.QuantumPeriods.riccati_N2`, `K3Atoms.QuantumPeriods.wkb_riccati_2` | K3Atoms.QuantumPeriods |  |
| l. 4562 | 4562 | `K3Atoms.QuantumPeriods.N1_eq` | K3Atoms.QuantumPeriods |  |
| l. 4563–4566 | 4563–4566 | `K3Atoms.PeriodLink.s2_eq`, `K3Atoms.QuantumPeriods.N2_eq_paper` | K3Atoms.PeriodLink, K3Atoms.QuantumPeriods |  |
| l. 4568–4570 | 4568–4570 | `K3Atoms.PeriodLink.Z0` | K3Atoms.PeriodLink |  |
| l. 4569–4570 | 4569–4570 | `K3Atoms.PeriodLink.perZ2` | K3Atoms.PeriodLink |  |
| l. 4580–4581 | 4580–4581 | `K3Atoms.PeriodLink.perA`, `K3Atoms.PeriodLink.perB` | K3Atoms.PeriodLink |  |
| `eq:det-Z2red` | 4584 | `K3Atoms.PeriodLink.Z2red_paper`, `K3Atoms.PeriodLink.Z2red_paper_AB`, `K3Atoms.Periods.Z2_exact_form_C`, `K3Atoms.Periods.Z2_period`, `K3Atoms.QuantumPeriods.alpha2`, `K3Atoms.QuantumPeriods.beta2`, `K3Atoms.QuantumPeriods.Z2_certificate`, `K3Atoms.QuantumPeriods.Z2_exact_form`, `K3Atoms.RealPeriods.CycleData.Z2red`, `K3Atoms.RealPeriods.Z2red_A`, `K3Atoms.RealPeriods.Z2red_B` | K3Atoms.PeriodLink, K3Atoms.Periods, K3Atoms.QuantumPeriods, K3Atoms.RealPeriods |  |
| l. 4589 | 4589 | `K3Atoms.PeriodLink.hasDerivAt_Z0_b`, `K3Atoms.PeriodLink.hasDerivAt_Z0_a`, `K3Atoms.PeriodLink.two_deriv_Z0`, `K3Atoms.PeriodLink.hasFDerivAt_Z0` | K3Atoms.PeriodLink | `hasDerivAt_Z0_b`: Partial derivative at the base point (the total differential is `hasFDerivAt_Z0`). `a, b` label the base point; no hypothesis `Q = x³ + ax + b`.; `hasDerivAt_Z0_a`: Partial derivative at the base point (the total differential is `hasFDerivAt_Z0`). `a, b` label the base point; no hypothesis `Q = x³ + ax + b`.; `two_deriv_Z0`: Partial derivatives at the base point (the total differential is `hasFDerivAt_Z0`). `a, b` label the base point; no hypothesis `Q = x³ + ax + b`.; `hasFDerivAt_Z0`: At the base point `(a, b)` (the only point where `Z0`, built from a principal root, is claimed to be the period); `a, b` label the base point, no hypothesis `Q = x³ + ax + b`. |
| l. 4591–4594 | 4591–4594 | `K3Atoms.Periods.Z2_exact_form_C`, `K3Atoms.Periods.Z4_exact_form_C`, `K3Atoms.Periods.Z4_period`, `K3Atoms.QuantumPeriods.Z2_certificate`, `K3Atoms.QuantumPeriods.Z4_certificate`, `K3Atoms.QuantumPeriods.Z2_exact_form`, `K3Atoms.QuantumPeriods.Z4_exact_form`, `K3Atoms.RealPeriods.CycleData.Z4red`, `K3Atoms.RealPeriods.Z4red_AB` | K3Atoms.Periods, K3Atoms.QuantumPeriods, K3Atoms.RealPeriods |  |
| l. 4594–4596 | 4594–4596 | `K3Atoms.QuantumPeriods.riccati_N3`, `K3Atoms.QuantumPeriods.riccati_N4`, `K3Atoms.QuantumPeriods.gd_unique_Z2`, `K3Atoms.QuantumPeriods.gd_unique_Z4`, `K3Atoms.QuantumPeriods.Z2_coeffs_unique`, `K3Atoms.QuantumPeriods.wkb_riccati_3`, `K3Atoms.QuantumPeriods.wkb_riccati_4` | K3Atoms.QuantumPeriods |  |
| l. 4596–4602 | 4596–4602 | `K3Atoms.PeriodLink.cycleA_collapse`, `K3Atoms.PeriodLink.cycleB_collapse`, `K3Atoms.PeriodLink.Z2red_paper_AB`, `K3Atoms.PeriodLink.periods_AB_real`, `K3Atoms.RealPeriods.CycleData`, `K3Atoms.RealPeriods.CycleData.branch`, `K3Atoms.RealPeriods.CycleData.circle`, `K3Atoms.RealPeriods.cycleA`, `K3Atoms.RealPeriods.cycleB`, `K3Atoms.RealPeriods.Z2red_A`, `K3Atoms.RealPeriods.Z2red_B` | K3Atoms.PeriodLink, K3Atoms.RealPeriods |  |
| l. 4602–4603 | 4602–4603 | `K3Atoms.PeriodLink.two_deriv_Z0` | K3Atoms.PeriodLink | `two_deriv_Z0`: Partial derivatives at the base point (the total differential is `hasFDerivAt_Z0`). `a, b` label the base point; no hypothesis `Q = x³ + ax + b`. |
| `rem:det-poisson` | 4608 | `K3Atoms.WKBAlgebra.poisson_form` | K3Atoms.WKBAlgebra |  |
| `eq:det-Z2` | 4612 | `K3Atoms.WKBAlgebra.poisson_form_algebra`, `K3Atoms.WKBAlgebra.poisson_form` | K3Atoms.WKBAlgebra |  |
| `eq:det-dict2` | 4626 | `K3Atoms.DetJumps.qpTail`, `K3Atoms.DetJumps.DetJumpData.detSeries`, `K3Atoms.DetJumps.DetJumpData.logD`, `K3Atoms.HWKB.WKBLead.dict2`, `K3Atoms.HWKB.WKBLead.logD_lead`, `K3Atoms.HWKB.HypWKB.dict2`, `K3Atoms.HWKB.HypWKB.logD_expansion` | K3Atoms.ConjJumps, K3Atoms.HWKBConsequences |  |
| l. 4638 | 4638 | `K3Atoms.Periods.Z2_slice_period`, `K3Atoms.Periods.Z4_slice_period`, `K3Atoms.QuantumPeriods.Z2_symmetric_slice` | K3Atoms.Periods, K3Atoms.QuantumPeriods |  |
| `rem:det-joyce` | 4678 | `K3Atoms.DetJumps.joyce_coeffs`, `K3Atoms.DetJumps.joyce_pairing_inverse` | K3Atoms.ConjJumps |  |

### 9.2 All orders: exactness of the corrections and the divisor current

| Reference | v3 line | Lean declaration(s) | Module | Caveat |
|---|---|---|---|---|
| `prop:det-allorders` | 4704 | `K3Atoms.DetJumps.DetJumpData.vorosSeries` | K3Atoms.ConjJumps |  |
| `cor:det-flat` | 4729 | `K3Atoms.DetJumps.DetJumpData.detSeries` | K3Atoms.ConjJumps |  |

### 9.3 The elementary factors

| Reference | v3 line | Lean declaration(s) | Module | Caveat |
|---|---|---|---|---|
| `lem:det-ambiguity` | 4791 | `K3Atoms.DetAmbiguity.det_ambiguity` | K3Atoms.DetAmbiguity | `det_ambiguity`: Same zero divisor is modelled as `F = H * G` with `H` holomorphic and zero-free on `ℂ²` (equivalent for `G ≢ 0`; cited, not proved). The orders are those of the slices; "locally uniformly in the other variable" is not used, and any orders `< 2` in `a`, `< 1` in `b` suffice (`det_ambiguity_of_lt`). |
| l. 4802–4812 | 4802–4812 | `K3Atoms.DetAmbiguity.det_ambiguity_quotient` | K3Atoms.DetAmbiguity |  |
| l. 4803–4806 | 4803–4806 | `K3Atoms.DetAmbiguity.eq_exp_polynomial_of_mul`, `K3Atoms.DetAmbiguity.eq_exp_polynomial_of_mul` | K3Atoms.DetAmbiguity |  |
| l. 4830–4835 | 4830–4835 | `K3Atoms.HWKB.exists_zetaContinuation_of_wkb`, `K3Atoms.HWKB.det_log2_golden_of_wkb`, `K3Atoms.HWKB.det_log2_golden_of_lead`, `K3Atoms.VorosContinuation.zetaContinuationOfLogCanonProd`, `K3Atoms.VorosContinuation.exists_zetaContinuation_of_logCanonProd` | K3Atoms.HWKBVorosNoCont, K3Atoms.VorosContinuation | `exists_zetaContinuation_of_wkb`: only the first-order remainder of the WKB expansion is used, so only the first pole `5/4` of the paper's `5/4 − 5k/2` is reached; the sector hypothesis on the zeros is added.; `det_log2_golden_of_wkb`: the sector hypothesis on the zeros is added; of `(H_WKB)` (as in `HypWKB`) only the decomposition `D = e^{F + w}`, `\|e^w\| = 2` and the first-order remainder of the expansion are used.; `det_log2_golden_of_lead`: the sector hypothesis on the zeros is added; `(H_WKB)` only at leading order on the positive axis (`WKBLead`), weaker than v3's all-orders, sectorial (H_WKB).; `zetaContinuationOfLogCanonProd`: only the expansion to first order (a power remainder) is used, so only the first pole `5/4` of the paper's `5/4 − 5k/2` is reached; the sector hypothesis on the zeros is added.; `exists_zetaContinuation_of_logCanonProd`: only the first pole `5/4` is reached (first-order expansion); the sector hypothesis on the zeros is added. |
| l. 4830–4838 | 4830–4838 | `K3Atoms.HWKB.voros_of_wkb`, `K3Atoms.HWKB.DetAsympBase.ofVoros`, `K3Atoms.HWKB.DetAsymp.ofWKBLead`, `K3Atoms.HWKB.DetAsymp.ofWKB`, `K3Atoms.VorosDictionary.voros_dictionary` | K3Atoms.HWKBVoros, K3Atoms.VorosDictionary | `voros_of_wkb`: the continuation of `ζ_D` and the sector hypothesis are inputs, as for `voros_dictionary`; the WKB form of `D` enters only at leading order.; `ofVoros`: the continuation of `ζ_D` to `voroStrip` and the sector hypothesis are inputs, as for `voros_log_canonical`; the expansion `h` is an input here (derived from `(H_WKB)` in `DetAsymp.ofWKB`).; `voros_dictionary`: the continuation of `ζ_D` to `voroStrip` and its regularity at `0` and `1` are inputs (`C`, `hW`), and the sector hypothesis on the zeros is added; the paper also derives the continuation from the expansion (not formalized). |
| `eq:det-zeta0` | 4835 | `K3Atoms.HWKB.WKBLead.det_zeta0_wkb`, `K3Atoms.HWKB.HypWKB.det_zeta0_wkb`, `K3Atoms.HWKB.det_log2_golden_of_wkb`, `K3Atoms.HWKB.det_zeta0`, `K3Atoms.HWKB.det_log2_golden_of_zeros_lead`, `K3Atoms.HWKB.det_log2_golden_of_zeros`, `K3Atoms.HWKB.det_log2_golden_of_lead` | K3Atoms.HWKB, K3Atoms.HWKBVorosNoCont, K3Atoms.HWKBVoros | `det_log2_golden_of_wkb`: the sector hypothesis on the zeros is added; of `(H_WKB)` (as in `HypWKB`) only the decomposition `D = e^{F + w}`, `\|e^w\| = 2` and the first-order remainder of the expansion are used.; `det_zeta0`: Given the abstract `Hyp` (near repackaging); the faithful version from `HypWKB` is `HypWKB.det_zeta0_wkb`.; `det_log2_golden_of_zeros_lead`: the continuation of `ζ_D` (with `0`, `1` regular) and the sector hypothesis are inputs; `(H_WKB)` only at leading order on the positive axis (`WKBLead`), a theorem of classical asymptotics in the paper's setting, taken as a hypothesis.; `det_log2_golden_of_zeros`: the continuation of `ζ_D` (with `0`, `1` regular) and the sector hypothesis are inputs; `(H_WKB)` as in `HypWKB`.; `det_log2_golden_of_lead`: the sector hypothesis on the zeros is added; `(H_WKB)` only at leading order on the positive axis (`WKBLead`), weaker than v3's all-orders, sectorial (H_WKB). |
| `eq:det-zetanorm` | 4850 | `K3Atoms.DetHadamard.canonProd`, `K3Atoms.DetHadamard.zetaDet`, `K3Atoms.DetHadamard.zetaDet_zero`, `K3Atoms.DetHadamard.analyticOrderAt_zetaDet`, `K3Atoms.DetHadamard.hadamard_of_zeroData`, `K3Atoms.HWKB.DetDataCore`, `K3Atoms.HWKB.DetDataBase.ofZeroData`, `K3Atoms.HWKB.DetDataBase.ofZeroFamily`, `K3Atoms.HWKB.DetAsympCore`, `K3Atoms.HWKB.DetAsympBase.ofZeroData`, `K3Atoms.HWKB.DetAsympBase.ofZeroFamily`, `K3Atoms.HWKB.DetAsymp.ofVoros`, `K3Atoms.VorosSum.exp_voroLog`, `K3Atoms.VorosZetaReg.shiftZeta`, `K3Atoms.VorosZetaReg.regCont_eq_shiftZeta`, `K3Atoms.VorosZetaReg.zetaDet_eq_exp_neg_deriv_regCont`, `K3Atoms.VorosZetaReg.zetaDet_eq_exp_neg_deriv_of_eqOn`, `K3Atoms.ZetaSign.canonProd`, `K3Atoms.ZetaSign.detZeta`, `K3Atoms.ZetaSign.prod_eq_zetanorm`, `K3Atoms.ZetaSign.detZeta_eq_prod`, `K3Atoms.ZetaSign.detZeta_eq` | K3Atoms.DetHadamard, K3Atoms.HWKB, K3Atoms.HWKBVoros, K3Atoms.VorosSum, K3Atoms.VorosZetaReg, K3Atoms.ZetaSign | `zetaDet_eq_exp_neg_deriv_regCont`: proved on the positive axis `a ≥ 0` (the paper states it for the determinant as a function of `a`); the sector hypothesis on the zeros is added (for `exp_voroLog`).; `zetaDet_eq_exp_neg_deriv_of_eqOn`: as for `zetaDet_eq_exp_neg_deriv_regCont` (positive axis, sector hypothesis). |
| l. 4857–4859 | 4857–4859 | `K3Atoms.ZetaSign.logDeriv_canonProd_zero`, `K3Atoms.ZetaSign.logDeriv_zetanorm_zero` | K3Atoms.ZetaSign |  |
| l. 4857–4860 | 4857–4860 | `K3Atoms.ZetaSign.detZeta_eq` | K3Atoms.ZetaSign |  |
| l. 4858–4859 | 4858–4859 | `K3Atoms.DetHadamard.hasDerivAt_zetaDet_zero` | K3Atoms.DetHadamard |  |
| `eq:det-kappa` | 4862 | `K3Atoms.DetHadamard.exists_hadamard_zetaDet`, `K3Atoms.DetHadamard.hadamard_kappa`, `K3Atoms.DetHadamard.hadamard_of_zeroData`, `K3Atoms.HWKB.DetDataBase`, `K3Atoms.HWKB.DetDataCore`, `K3Atoms.HWKB.DetDataBase.ofZeroData`, `K3Atoms.HWKB.DetData`, `K3Atoms.HWKB.DetDataBase.ofZeroFamily`, `K3Atoms.HWKB.DetAsympBase`, `K3Atoms.HWKB.DetAsympCore`, `K3Atoms.HWKB.DetAsympBase.ofZeroData`, `K3Atoms.HWKB.DetAsymp`, `K3Atoms.HWKB.DetAsympBase.ofZeroFamily`, `K3Atoms.HWKB.DetAsymp.ofVoros` | K3Atoms.DetHadamard, K3Atoms.HWKB, K3Atoms.HWKBVoros |  |
| l. 4869–4870 | 4869–4870 | `K3Atoms.DetHadamard.kappa0`, `K3Atoms.DetHadamard.kappa1` | K3Atoms.DetHadamard |  |
| l. 4871–4873 | 4871–4873 | `K3Atoms.HWKB.zetaScaled` | K3Atoms.HWKB |  |
| `eq:det-anomaly` | 4875 | `K3Atoms.HWKB.WKBLead.det_anomaly_vanishes_wkb`, `K3Atoms.HWKB.HypWKB.det_anomaly_vanishes_wkb`, `K3Atoms.HWKB.det_anomaly`, `K3Atoms.HWKB.det_anomaly_vanishes` | K3Atoms.HWKB | `det_anomaly_vanishes`: Given the abstract `Hyp` (near repackaging); the faithful version from `HypWKB` is `HypWKB.det_anomaly_vanishes_wkb`. |
| `prop:det-elem` | 4916 | `K3Atoms.SpecialValues.sum_omega_pow` | K3Atoms.SpecialValues |  |

### 9.4 Numerical verification on the symmetric slice

| Reference | v3 line | Lean declaration(s) | Module | Caveat |
|---|---|---|---|---|
| l. 4970–4972 | 4970–4972 | `K3Atoms.GammaValues.y00`, `K3Atoms.GammaValues.y01` | K3Atoms.GammaValues |  |
| l. 5055 | 5055 | `K3Atoms.SpecialValues.norm_adjacent_wronskian` | K3Atoms.SpecialValues |  |
| l. 5058–5062 | 5058–5062 | `K3Atoms.Periods.Z4_exact_form_C`, `K3Atoms.Periods.Z4_period`, `K3Atoms.QuantumPeriods.alpha4`, `K3Atoms.QuantumPeriods.beta4`, `K3Atoms.QuantumPeriods.Z4_certificate`, `K3Atoms.QuantumPeriods.Z4_exact_form` | K3Atoms.Periods, K3Atoms.QuantumPeriods |  |
| l. 5063–5065 | 5063–5065 | `K3Atoms.QuantumPeriods.alpha4IMS` | K3Atoms.QuantumPeriods |  |
| l. 5068–5071 | 5068–5071 | `K3Atoms.QuantumPeriods.gd_unique_Z4`, `K3Atoms.QuantumPeriods.Z4_coeffs_unique`, `K3Atoms.QuantumPeriods.Z4_no_certificate_2467` | K3Atoms.QuantumPeriods |  |
| l. 5072–5073 | 5072–5073 | `K3Atoms.QuantumPeriods.Z4_symmetric_slice` | K3Atoms.QuantumPeriods |  |
| l. 5072–5074 | 5072–5074 | `K3Atoms.Periods.Z2_slice_period`, `K3Atoms.Periods.Z4_slice_period`, `K3Atoms.QuantumPeriods.Z2_symmetric_slice` | K3Atoms.Periods, K3Atoms.QuantumPeriods |  |
| `eq:det-twoterm` | 5133 | `K3Atoms.DetJumps.DetJumpData.slice_conjAt_iff` | K3Atoms.ConjJumps |  |

### 9.5 The zero divisor on the symmetric slice

| Reference | v3 line | Lean declaration(s) | Module | Caveat |
|---|---|---|---|---|
| l. 5159–5161 | 5159–5161 | `K3Atoms.WronskianConjugation.not_both_zero`, `K3Atoms.WronskianConjugation.conj_pair_ne_zero` | K3Atoms.WronskianConjugation |  |
| `lem:det-reflection` | 5165 | `K3Atoms.HWKB.DetDataCore.ofZeros`, `K3Atoms.HWKB.DetAsympCore.ofZeros`, `K3Atoms.SpecialValues.reflection_at_zero`, `K3Atoms.SpecialValues.D00_on_line`, `K3Atoms.SpecialValues.reflection_logDeriv_at_zero`, `K3Atoms.ZetaReflection.lamRefl`, `K3Atoms.ZetaReflection.ZeroData` | K3Atoms.HWKB, K3Atoms.SpecialValues, K3Atoms.ZetaReflection |  |
| l. 5181–5183 | 5181–5183 | `K3Atoms.WronskianConjugation.not_both_zero`, `K3Atoms.WronskianConjugation.conj_pair_ne_zero` | K3Atoms.WronskianConjugation |  |
| `lem:det-tworay` | 5203 | `K3Atoms.DetTwoRay.twoRayProduct`, `K3Atoms.DetTwoRay.prefactor_eq`, `K3Atoms.DetTwoRay.rayIndicator_pi_of_mem_Icc_zero_pi`, `K3Atoms.DetTwoRay.rayIndicator_pi_of_mem_Icc_pi_two_pi`, `K3Atoms.DetTwoRay.rayIndicator_three_pi_div_five_of_mem_Icc_zero`, `K3Atoms.DetTwoRay.rayIndicator_three_pi_div_five_of_mem_Icc`, `K3Atoms.DetTwoRay.arc_sum_one`, `K3Atoms.DetTwoRay.arc_sum_two`, `K3Atoms.DetTwoRay.arc_sum_three`, `K3Atoms.DetTwoRay.rayIndicator_add_eq_threeArc`, `K3Atoms.DetTwoRay.threeArc_zero`, `K3Atoms.DetTwoRay.threeArc_pi`, `K3Atoms.DetTwoRay.indicator_twoRayProduct_of_off_rays`, `K3Atoms.DetTwoRay.indicator_twoRayProduct_zero`, `K3Atoms.DetTwoRay.single_ray`, `K3Atoms.DetTwoRay.det_tworay`, `K3Atoms.DetTwoRay.det_tworay_values`, `K3Atoms.LevinCartan.exists_isC0Set_rayProduct_of_hasDiscDensityLE`, `K3Atoms.LevinCartan.single_ray_near_of_hasDiscDensityLE`, `K3Atoms.DetTwoRay.indicator`, `K3Atoms.DetTwoRay.IsC0Set`, `K3Atoms.DetTwoRay.IsCRG`, `K3Atoms.DetTwoRay.RegularDensity`, `K3Atoms.DetTwoRay.rayProduct`, `K3Atoms.DetTwoRay.rayIndicator`, `K3Atoms.LevinIndicator.indicator_rayProduct_self`, `K3Atoms.LevinNear.single_ray_near`, `K3Atoms.LevinProduct.isCRG_mul` | K3Atoms.DetTwoRay, K3Atoms.LevinCartan, K3Atoms.LevinGrowth, K3Atoms.LevinIndicator, K3Atoms.LevinNear, K3Atoms.LevinProduct | `indicator_twoRayProduct_of_off_rays`: The formula off the two zero rays, by the off-ray single-ray theorem alone; the full lemma (completely regular growth, all `θ`, including `h(π) = β`) is `det_tworay`. |
| `eq:det-threearc` | 5209 | `K3Atoms.DetTwoRay.arcA`, `K3Atoms.DetTwoRay.arcC`, `K3Atoms.DetTwoRay.threeArc` | K3Atoms.DetTwoRay |  |
| l. 5222 | 5222 | `K3Atoms.DetTwoRay.indicator_twoRayProduct_zero`, `K3Atoms.DetTwoRay.det_tworay_values` | K3Atoms.DetTwoRay |  |
| l. 5226–5232 | 5226–5232 | `K3Atoms.LevinCartan.exists_isC0Set_rayProduct_of_hasDiscDensityLE`, `K3Atoms.LevinCartan.single_ray_near_of_hasDiscDensityLE`, `K3Atoms.LevinIndicator.indicator_rayProduct_self`, `K3Atoms.LevinNear.single_ray_near` | K3Atoms.LevinCartan, K3Atoms.LevinIndicator, K3Atoms.LevinNear |  |
| l. 5226–5234 | 5226–5234 | `K3Atoms.DetTwoRay.single_ray`, `K3Atoms.DetTwoRay.rayIndicator`, `K3Atoms.LevinProduct.isCRG_mul` | K3Atoms.DetTwoRay, K3Atoms.LevinGrowth, K3Atoms.LevinProduct |  |
| l. 5234–5235 | 5234–5235 | `K3Atoms.DetTwoRay.prefactor_eq` | K3Atoms.DetTwoRay |  |
| l. 5234–5249 | 5234–5249 | `K3Atoms.DetTwoRay.rayIndicator_add_eq_threeArc`, `K3Atoms.DetTwoRay.indicator_twoRayProduct_of_off_rays`, `K3Atoms.DetTwoRay.det_tworay` | K3Atoms.DetTwoRay | `indicator_twoRayProduct_of_off_rays`: The formula off the two zero rays, by the off-ray single-ray theorem alone; the full lemma (completely regular growth, all `θ`, including `h(π) = β`) is `det_tworay`. |
| l. 5236–5248 | 5236–5248 | `K3Atoms.DetTwoRay.rayIndicator_pi_of_mem_Icc_zero_pi`, `K3Atoms.DetTwoRay.rayIndicator_pi_of_mem_Icc_pi_two_pi`, `K3Atoms.DetTwoRay.rayIndicator_three_pi_div_five_of_mem_Icc_zero`, `K3Atoms.DetTwoRay.rayIndicator_three_pi_div_five_of_mem_Icc` | K3Atoms.DetTwoRay |  |
| l. 5249 | 5249 | `K3Atoms.DetTwoRay.arc_sum_one`, `K3Atoms.DetTwoRay.arc_sum_two`, `K3Atoms.DetTwoRay.arc_sum_three` | K3Atoms.DetTwoRay |  |
| `rem:det-oneray` | 5252 | `K3Atoms.DetTwoRay.oneray`, `K3Atoms.DetTwoRay.oneray_pi_zero`, `K3Atoms.DetTwoRay.oneray_pi_pi`, `K3Atoms.DetTwoRay.oneray_reflected_zero`, `K3Atoms.DetTwoRay.oneray_reflected_pi`, `K3Atoms.DetTwoRay.oneray_comparison`, `K3Atoms.DetTwoRay.indicator_oneray_zero` | K3Atoms.DetTwoRay |  |

### 9.6 Consequences for the zeta normalisation

| Reference | v3 line | Lean declaration(s) | Module | Caveat |
|---|---|---|---|---|
| `eq:det-D0` | 5379 | `K3Atoms.GammaValues.D0_from_gamma`, `K3Atoms.HWKB.DetDataBase`, `K3Atoms.HWKB.DetData`, `K3Atoms.HWKB.DetAsympBase`, `K3Atoms.HWKB.DetAsymp`, `K3Atoms.SpecialValues.D00`, `K3Atoms.SpecialValues.D00_of_sibuya`, `K3Atoms.SpecialValues.bessel_form`, `K3Atoms.SpecialValues.norm_D00`, `K3Atoms.SpecialValues.arg_D00` | K3Atoms.GammaValues, K3Atoms.HWKB, K3Atoms.SpecialValues |  |
| l. 5385–5386 | 5385–5386 | `K3Atoms.SpecialValues.im_D00` | K3Atoms.SpecialValues |  |
| l. 5387–5389 | 5387–5389 | `K3Atoms.GammaValues.y00_mul_y01` | K3Atoms.GammaValues |  |
| l. 5390–5392 | 5390–5392 | `K3Atoms.SpecialValues.one_add_omega_mul_wronskian`, `K3Atoms.SpecialValues.D00_of_sibuya` | K3Atoms.SpecialValues |  |
| `eq:det-zeta-refl` | 5408 | `K3Atoms.HWKB.DetData`, `K3Atoms.HWKB.DetDataCore.ofZeros`, `K3Atoms.HWKB.DetDataBase.ofZeroFamily`, `K3Atoms.HWKB.DetAsymp`, `K3Atoms.HWKB.DetAsympCore.ofZeros`, `K3Atoms.HWKB.DetAsympBase.ofZeroFamily`, `K3Atoms.SpecialValues.omegaPow`, `K3Atoms.SpecialValues.zeta_refl_consequences`, `K3Atoms.ZetaReflection.lamRefl`, `K3Atoms.ZetaReflection.lamRefl_cpow_neg`, `K3Atoms.ZetaReflection.ZeroData`, `K3Atoms.ZetaReflection.ZeroData.zeta`, `K3Atoms.ZetaReflection.ZeroData.zeta_refl`, `K3Atoms.ZetaReflection.ZetaContinuation`, `K3Atoms.ZetaReflection.ZetaContinuation.refl_eqOn`, `K3Atoms.ZetaReflection.ZetaContinuation.zeta_refl_nhds_zero`, `K3Atoms.ZetaReflection.ZetaContinuation.zeta_refl_one` | K3Atoms.HWKB, K3Atoms.SpecialValues, K3Atoms.ZetaReflection |  |
| `eq:det-zeta-real` | 5417 | `K3Atoms.HWKB.WKBLead.zeta_deriv_real_wkb`, `K3Atoms.HWKB.HypWKB.zeta_deriv_real_wkb`, `K3Atoms.HWKB.zeta_deriv_real`, `K3Atoms.SpecialValues.zeta_refl_consequences` | K3Atoms.HWKB, K3Atoms.SpecialValues | `zeta_deriv_real`: Given the abstract `Hyp` (near repackaging); the faithful version from `HypWKB` is `HypWKB.zeta_deriv_real_wkb`. |
| l. 5421–5424 | 5421–5424 | `K3Atoms.HWKB.WKBLead.zetanorm_canonical`, `K3Atoms.HWKB.HypWKB.zetanorm_canonical` | K3Atoms.HWKBConsequences |  |
| `lem:det-strip` | 5426 | `K3Atoms.StripContour.im_walk_o_p_ne_zero`, `K3Atoms.StripContour.im_walk_o_m_ne_zero`, `K3Atoms.StripContour.im_walk_ne_zero`, `K3Atoms.StripContour.im_upperPath_ne_zero`, `K3Atoms.StripContour.im_lowerPath_ne_zero` | K3Atoms.StripContour | `im_walk_o_p_ne_zero`: "All paths" modelled as edge walks (lifts of paths through the edges `[0, ±i√a]`, either sheet); that every path is homotopic to one, and homotopy invariance, stay on paper.; `im_walk_o_m_ne_zero`: "All paths" modelled as edge walks (lifts of paths through the edges `[0, ±i√a]`, either sheet); that every path is homotopic to one, and homotopy invariance, stay on paper.; `im_walk_ne_zero`: "All paths" modelled as edge walks (lifts of paths through the edges `[0, ±i√a]`, either sheet); that every path is homotopic to one, and homotopy invariance, stay on paper.; `im_upperPath_ne_zero`: Along the model path `i√a → 0 → x₀` (branch continued through the upper half-plane); that a phase-0 trajectory gives the same integral (Cauchy) stays on paper.; `im_lowerPath_ne_zero`: Along the model path `−i√a → 0 → x₀` (conjugate branch, through the lower half-plane); that a phase-0 trajectory gives the same integral (Cauchy) stays on paper. |
| l. 5444–5446 | 5444–5446 | `K3Atoms.StripContour.Ap_eq_exp`, `K3Atoms.StripContour.Am_eq_exp`, `K3Atoms.StripContour.walk_o_p`, `K3Atoms.StripContour.walk_o_m`, `K3Atoms.StripContour.edge_branch` | K3Atoms.StripContour | `walk_o_p`: "All paths" modelled as edge walks (lifts of paths through the edges `[0, ±i√a]`, either sheet); that every path is homotopic to one, and homotopy invariance, stay on paper.; `walk_o_m`: "All paths" modelled as edge walks (lifts of paths through the edges `[0, ±i√a]`, either sheet); that every path is homotopic to one, and homotopy invariance, stay on paper. |
| l. 5444–5448 | 5444–5448 | `K3Atoms.StripLemma.im_period_ne_zero` | K3Atoms.StripLemma |  |
| l. 5446–5448 | 5446–5448 | `K3Atoms.StripContour.im_walk_o_p`, `K3Atoms.StripContour.im_walk_o_m`, `K3Atoms.StripContour.im_walk_o_p_ne_zero`, `K3Atoms.StripContour.im_walk_o_m_ne_zero`, `K3Atoms.StripContour.im_walk_ne_zero` | K3Atoms.StripContour | `im_walk_o_p`: "All paths" modelled as edge walks (lifts of paths through the edges `[0, ±i√a]`, either sheet); that every path is homotopic to one, and homotopy invariance, stay on paper.; `im_walk_o_m`: "All paths" modelled as edge walks (lifts of paths through the edges `[0, ±i√a]`, either sheet); that every path is homotopic to one, and homotopy invariance, stay on paper.; `im_walk_o_p_ne_zero`: "All paths" modelled as edge walks (lifts of paths through the edges `[0, ±i√a]`, either sheet); that every path is homotopic to one, and homotopy invariance, stay on paper.; `im_walk_o_m_ne_zero`: "All paths" modelled as edge walks (lifts of paths through the edges `[0, ±i√a]`, either sheet); that every path is homotopic to one, and homotopy invariance, stay on paper.; `im_walk_ne_zero`: "All paths" modelled as edge walks (lifts of paths through the edges `[0, ±i√a]`, either sheet); that every path is homotopic to one, and homotopy invariance, stay on paper. |
| l. 5451–5452 | 5451–5452 | `K3Atoms.StripContour.continuousOn_sqrtQ_closedQuadrant` | K3Atoms.StripContour |  |
| l. 5451–5455 | 5451–5455 | `K3Atoms.StripContour.im_upperPath` | K3Atoms.StripContour | `im_upperPath`: Along the model path `i√a → 0 → x₀` (branch continued through the upper half-plane); that a phase-0 trajectory gives the same integral (Cauchy) stays on paper. |
| l. 5451–5456 | 5451–5456 | `K3Atoms.StripContour.im_upperPath_ne_zero`, `K3Atoms.StripLemma.strip_im_ne_zero` | K3Atoms.StripContour, K3Atoms.StripLemma | `im_upperPath_ne_zero`: Along the model path `i√a → 0 → x₀` (branch continued through the upper half-plane); that a phase-0 trajectory gives the same integral (Cauchy) stays on paper. |
| l. 5455–5456 | 5455–5456 | `K3Atoms.StripContour.im_lowerPath_ne_zero` | K3Atoms.StripContour | `im_lowerPath_ne_zero`: Along the model path `−i√a → 0 → x₀` (conjugate branch, through the lower half-plane); that a phase-0 trajectory gives the same integral (Cauchy) stays on paper. |
| `prop:det-log2` | 5496 | `K3Atoms.HWKB.WKBLead.det_log2_wkb`, `K3Atoms.HWKB.HypWKB.det_log2_wkb`, `K3Atoms.HWKB.det_log2_golden_of_wkb`, `K3Atoms.HWKB.det_log2`, `K3Atoms.HWKB.det_log2_golden_of_zeros_lead`, `K3Atoms.HWKB.det_log2_golden_of_zeros`, `K3Atoms.HWKB.det_log2_golden_of_lead` | K3Atoms.HWKB, K3Atoms.HWKBVorosNoCont, K3Atoms.HWKBVoros | `det_log2_golden_of_wkb`: the sector hypothesis on the zeros is added; of `(H_WKB)` (as in `HypWKB`) only the decomposition `D = e^{F + w}`, `\|e^w\| = 2` and the first-order remainder of the expansion are used.; `det_log2`: Given the abstract `Hyp` (near repackaging); the faithful version from `HypWKB` is `HypWKB.det_log2_wkb`.; `det_log2_golden_of_zeros_lead`: the continuation of `ζ_D` (with `0`, `1` regular) and the sector hypothesis are inputs; `(H_WKB)` only at leading order on the positive axis (`WKBLead`), a theorem of classical asymptotics in the paper's setting, taken as a hypothesis.; `det_log2_golden_of_zeros`: the continuation of `ζ_D` (with `0`, `1` regular) and the sector hypothesis are inputs; `(H_WKB)` as in `HypWKB`.; `det_log2_golden_of_lead`: the sector hypothesis on the zeros is added; `(H_WKB)` only at leading order on the positive axis (`WKBLead`), weaker than v3's all-orders, sectorial (H_WKB). |
| l. 5512–5523 | 5512–5523 | `K3Atoms.HWKB.HypWKB`, `K3Atoms.HWKB.WKBData` | K3Atoms.HWKB, K3Atoms.HWKBVoros | `HypWKB`: Builds in `\|W[ψ₋, ψ₊]\| = 2` and the step-(ii) identification (beyond v3's (H_WKB) wording; v3's description of the checks does list them).; `WKBData`: as for `HypWKB` (builds in `\|W[ψ₋, ψ₊]\| = 2` and the step-(ii) identification). |
| l. 5519–5529 | 5519–5529 | `K3Atoms.HWKB.WKBLead.toHyp`, `K3Atoms.HWKB.HypWKB.toHyp` | K3Atoms.HWKB |  |
| l. 5530–5540 | 5530–5540 | `K3Atoms.HWKB.tendsto_logCanonProd_of_wkb`, `K3Atoms.HWKB.voros_of_wkb`, `K3Atoms.HWKB.logCanonProd_sub_eventuallyEq_of_wkb`, `K3Atoms.HWKB.isBigO_logCanonProd_of_wkb`, `K3Atoms.HWKB.Hyp`, `K3Atoms.HWKB.WKBLead.coeffs`, `K3Atoms.HWKB.WKBLead.toHyp`, `K3Atoms.HWKB.HypWKB.coeffs`, `K3Atoms.HWKB.HypWKB.toHyp`, `K3Atoms.HWKB.DetAsymp.ofWKBLead`, `K3Atoms.HWKB.DetAsymp.ofWKB` | K3Atoms.HWKBVoros, K3Atoms.HWKBVorosNoCont, K3Atoms.HWKB | `voros_of_wkb`: the continuation of `ζ_D` and the sector hypothesis are inputs, as for `voros_dictionary`; the WKB form of `D` enters only at leading order. |
| l. 5534–5537 | 5534–5537 | `K3Atoms.HWKB.DetAsympBase.ofVoros`, `K3Atoms.HWKB.DetAsympBase.ofVoros_coeffs`, `K3Atoms.HWKB.DetAsymp.ofVoros`, `K3Atoms.VorosDictionary.voros_log_canonical` | K3Atoms.HWKBVoros, K3Atoms.VorosDictionary | `ofVoros`: the continuation of `ζ_D` to `voroStrip` and the sector hypothesis are inputs, as for `voros_log_canonical`; the expansion `h` is an input here (derived from `(H_WKB)` in `DetAsymp.ofWKB`).; `voros_log_canonical`: as for `voros_dictionary`; the constant term is `0` for the pinned branch `voroLog` (for another branch of `log Δ_ζ` it is in `2πiℤ`). |
| `cor:det-golden` | 5543 | `K3Atoms.HWKB.WKBLead.det_golden_wkb`, `K3Atoms.HWKB.HypWKB.det_golden_wkb`, `K3Atoms.HWKB.det_log2_golden_of_wkb`, `K3Atoms.HWKB.det_golden`, `K3Atoms.HWKB.det_log2_golden_of_zeros_lead`, `K3Atoms.HWKB.det_log2_golden_of_zeros`, `K3Atoms.HWKB.det_log2_golden_of_lead`, `K3Atoms.SpecialValues.norm_D00_div_two`, `K3Atoms.SpecialValues.golden_algebra` | K3Atoms.HWKB, K3Atoms.HWKBVorosNoCont, K3Atoms.HWKBVoros, K3Atoms.SpecialValues | `det_log2_golden_of_wkb`: the sector hypothesis on the zeros is added; of `(H_WKB)` (as in `HypWKB`) only the decomposition `D = e^{F + w}`, `\|e^w\| = 2` and the first-order remainder of the expansion are used.; `det_golden`: Given the abstract `Hyp` (near repackaging); the faithful version from `HypWKB` is `HypWKB.det_golden_wkb`.; `det_log2_golden_of_zeros_lead`: the continuation of `ζ_D` (with `0`, `1` regular) and the sector hypothesis are inputs; `(H_WKB)` only at leading order on the positive axis (`WKBLead`), a theorem of classical asymptotics in the paper's setting, taken as a hypothesis.; `det_log2_golden_of_zeros`: the continuation of `ζ_D` (with `0`, `1` regular) and the sector hypothesis are inputs; `(H_WKB)` as in `HypWKB`.; `det_log2_golden_of_lead`: the sector hypothesis on the zeros is added; `(H_WKB)` only at leading order on the positive axis (`WKBLead`), weaker than v3's all-orders, sectorial (H_WKB). |
| `eq:det-golden` | 5545 | `K3Atoms.HWKB.det_golden`, `K3Atoms.SpecialValues.golden_algebra` | K3Atoms.HWKB, K3Atoms.SpecialValues | `det_golden`: Given the abstract `Hyp` (near repackaging); the faithful version from `HypWKB` is `HypWKB.det_golden_wkb`. |
| l. 5554–5559 | 5554–5559 | `K3Atoms.SpecialValues.norm_D00_div_two` | K3Atoms.SpecialValues |  |
| l. 5581–5587 | 5581–5587 | `K3Atoms.SpecialValues.sum_omega_pow` | K3Atoms.SpecialValues |  |
| l. 5581–5588 | 5581–5588 | `K3Atoms.HWKB.assembly_hadamard` | K3Atoms.HWKBConsequences |  |
| l. 5582–5590 | 5582–5590 | `K3Atoms.HWKB.WKBLead.assembly_wkb`, `K3Atoms.HWKB.HypWKB.assembly_wkb` | K3Atoms.HWKBConsequences |  |
| l. 5587–5589 | 5587–5589 | `K3Atoms.HWKB.assembly_const_of_wkb`, `K3Atoms.HWKB.WKBLead.assembly_const`, `K3Atoms.HWKB.HypWKB.assembly_const`, `K3Atoms.HWKB.assembly_const_of_zeros_lead`, `K3Atoms.HWKB.assembly_const_of_zeros`, `K3Atoms.HWKB.assembly_const_of_lead` | K3Atoms.HWKBVorosNoCont, K3Atoms.HWKBConsequences, K3Atoms.HWKBVoros |  |

### 9.7 The Painlev\'e~I dictionary along a trajectory

| Reference | v3 line | Lean declaration(s) | Module | Caveat |
|---|---|---|---|---|
| l. 5597–5601 | 5597–5601 | `K3Atoms.PainleveLaurent.q`, `K3Atoms.PainleveLaurent.laurent_coeffs_iff`, `K3Atoms.PainleveLaurent.laurent_residual` | K3Atoms.PainleveLaurent |  |
| l. 5621–5622 | 5621–5622 | `K3Atoms.SpecialValues.adjacent_wronskian_one`, `K3Atoms.SpecialValues.norm_adjacent_wronskian` | K3Atoms.SpecialValues |  |

## 10 Outlook

| Reference | v3 line | Lean declaration(s) | Module | Caveat |
|---|---|---|---|---|
| `conj:jumps` | 5869 | `K3Atoms.DetJumps.DetJumpData`, `K3Atoms.DetJumps.DetJumpData.jumpRHS`, `K3Atoms.DetJumps.DetJumpData.ConjJumpsAt`, `K3Atoms.DetJumps.ConjJumps`, `K3Atoms.DetJumps.conj_exp` | K3Atoms.ConjJumps | `ConjJumps`: Generic points of the active ray only (`GenericAt`: `γ` the only active class); the wall form (sum over active classes) is not formalised. Principal `log`, meant where `\|e^{−𝒱_γ}\| < 1`. |
| l. 5871–5874 | 5871–5874 | `K3Atoms.DetJumps.DetJumpData.Active` | K3Atoms.ConjJumps |  |
| l. 5888–5891 | 5888–5891 | `K3Atoms.DetJumps.DetJumpData.voros` | K3Atoms.ConjJumps |  |
| l. 5894–5897 | 5894–5897 | `K3Atoms.DetJumps.conj_jump_eq_U` | K3Atoms.ConjJumps |  |
| l. 5897–5904 | 5897–5904 | `K3Atoms.DetJumps.DetJumpData.slice_conjAt_iff` | K3Atoms.ConjJumps |  |
| l. 5911–5913 | 5911–5913 | `K3Atoms.DetJumps.pentagon_factors` | K3Atoms.ConjJumps |  |

## A The resonant product in detail

### A.1 Critical points and Hessians

| Reference | v3 line | Lean declaration(s) | Module | Caveat |
|---|---|---|---|---|
| l. 5997–6003 | 5997–6003 | `K3Atoms.MirrorModels.P1_logHessian`, `K3Atoms.MirrorModels.deriv_deriv_Wu` | K3Atoms.MirrorModels | `P1_logHessian`: Coefficient bookkeeping (a ring identity); the genuine log-Hessian is `deriv_deriv_Wu`. |
| `eq:app-hess` | 6005 | `K3Atoms.MirrorModels.P1_logHessian`, `K3Atoms.MirrorModels.P1xP1_critical`, `K3Atoms.MirrorModels.deriv_deriv_Wu`, `K3Atoms.MirrorModels.logHess`, `K3Atoms.MirrorModels.P1xP1_crit_data` | K3Atoms.MirrorModels | `P1_logHessian`: Coefficient bookkeeping (a ring identity); the genuine log-Hessian is `deriv_deriv_Wu`.; `P1xP1_critical`: Algebra only; the computed critical point, log-Hessian and determinant are `P1xP1_crit_data`. |

### A.4 The K\"unneth tables

| Reference | v3 line | Lean declaration(s) | Module | Caveat |
|---|---|---|---|---|
| `app:kunneth` | 6073 | `K3Atoms.KunnethTables.rhom` | K3Atoms.KunnethTables |  |
| l. 6075–6078 | 6075–6078 | `K3Atoms.KunnethTables.rhom` | K3Atoms.KunnethTables |  |
| l. 6087–6088 | 6087–6088 | `K3Atoms.KunnethTables.table_O_O10`, `K3Atoms.KunnethTables.table_O_O01` | K3Atoms.KunnethTables |  |
| l. 6089–6091 | 6089–6091 | `K3Atoms.KunnethTables.table_O10_O11`, `K3Atoms.KunnethTables.table_O01_O11` | K3Atoms.KunnethTables |  |
| l. 6092–6093 | 6092–6093 | `K3Atoms.KunnethTables.table_O_O11` | K3Atoms.KunnethTables |  |
| l. 6094–6095 | 6094–6095 | `K3Atoms.KunnethTables.table_O10_O01`, `K3Atoms.KunnethTables.table_O01_O10` | K3Atoms.KunnethTables |  |
| l. 6096–6097 | 6096–6097 | `K3Atoms.KunnethTables.table_O10_O`, `K3Atoms.KunnethTables.table_O01_O` | K3Atoms.KunnethTables |  |
| l. 6098–6100 | 6098–6100 | `K3Atoms.KunnethTables.table_O11_O10`, `K3Atoms.KunnethTables.table_O11_O01` | K3Atoms.KunnethTables |  |
| l. 6101 | 6101 | `K3Atoms.KunnethTables.table_O11_O` | K3Atoms.KunnethTables |  |
| l. 6105–6106 | 6105–6106 | `K3Atoms.KunnethTables.rhom_O_neg_one_left`, `K3Atoms.KunnethTables.rhom_O_neg_one_right`, `K3Atoms.KunnethTables.backward_has_neg_one` | K3Atoms.KunnethTables |  |
| l. 6107–6109 | 6107–6109 | `K3Atoms.KunnethTables.orthogonal_middle` | K3Atoms.KunnethTables |  |

### A.5 Gluing inequalities and the entry time

| Reference | v3 line | Lean declaration(s) | Module | Caveat |
|---|---|---|---|---|
| l. 6137–6155 | 6137–6155 | `K3Atoms.ExtExceptional.prodGlued_iff` | K3Atoms.ExtExceptional |  |
| l. 6140–6143 | 6140–6143 | `K3Atoms.ExtExceptional.prodGlued_iff_shifts` | K3Atoms.ExtExceptional |  |
| l. 6150–6152 | 6150–6152 | `K3Atoms.ExtExceptional.mixed_iff` | K3Atoms.ExtExceptional |  |
| l. 6154–6155 | 6154–6155 | `K3Atoms.ExtExceptional.prodGlued_diag_iff` | K3Atoms.ExtExceptional |  |

### A.7 The deformation: exact splitting, two clocks, wall splitting

| Reference | v3 line | Lean declaration(s) | Module | Caveat |
|---|---|---|---|---|
| l. 6205–6210 | 6205–6210 | `K3Atoms.SplittingTaylor.taylor3`, `K3Atoms.SplittingTaylor.splitting_isBigO` | K3Atoms.SplittingTaylor |  |
| l. 6211–6213 | 6211–6213 | `K3Atoms.SplittingTaylor.splitting_taylor_poly`, `K3Atoms.SplittingTaylor.splitting_bound` | K3Atoms.SplittingTaylor |  |
| l. 6214–6224 | 6214–6224 | `K3Atoms.MirrorModels.clock_parts` | K3Atoms.MirrorModels |  |
| l. 6249–6253 | 6249–6253 | `K3Atoms.EntryTime.detuned_two_walls` | K3Atoms.EntryTime |  |
| l. 6255–6256 | 6255–6256 | `K3Atoms.WallSplitting.separation_isBigO` | K3Atoms.WallSplitting |  |
| l. 6255–6258 | 6255–6258 | `K3Atoms.WallSplitting.separation_isBigO_sq` | K3Atoms.WallSplitting | `separation_isBigO_sq`: `τ₀(π − ψ) = τ₀(ψ)` is assumed for all real `ψ` (harmless: a symmetric extension exists and the conclusion is local at `π/2`); smoothness of `τ₀` is an input, as in the paper. |
| l. 6257–6258 | 6257–6258 | `K3Atoms.WallSplitting.deriv_zero_of_symm` | K3Atoms.WallSplitting | `deriv_zero_of_symm`: `τ₀(π − ψ) = τ₀(ψ)` is assumed for all real `ψ` (harmless: a symmetric extension exists and the conclusion is local at `π/2`); smoothness of `τ₀` is an input, as in the paper. |
| l. 6261–6266 | 6261–6266 | `K3Atoms.PhaseAlignment.flicker_times`, `K3Atoms.PhaseAlignment.flicker_spacing`, `K3Atoms.PhaseAlignment.flicker_spacing_tendsto` | K3Atoms.PhaseAlignment | `flicker_times`: Exactly affine gap; a gap of bounded rate is `flicker_spacing`, the asymptotic spacing for `g′ → s` is `flicker_spacing_tendsto`.; `flicker_spacing`: `g` is an abstract differentiable gap; the bounds on `g′` are hypotheses.; `flicker_spacing_tendsto`: `g` is an abstract differentiable gap and the rate `g′ → s` is the hypothesis (the paper's "when `g_B` grows at the rate `s_f`"); that the paper's `g_B` has this rate is not formalised. |

## B The determinant--period check at leading order

| Reference | v3 line | Lean declaration(s) | Module | Caveat |
|---|---|---|---|---|
| l. 6294–6297 | 6294–6297 | `K3Atoms.StripContour.β` | K3Atoms.StripContour |  |

### Route $\alpha$: zero density to growth

| Reference | v3 line | Lean declaration(s) | Module | Caveat |
|---|---|---|---|---|
| l. 6316–6319 | 6316–6319 | `K3Atoms.BetaMellin.integral_mellin_one_add`, `K3Atoms.BetaMellin.integral_mellin_one_add_sub` | K3Atoms.Mathlib.BetaMellin | `integral_mellin_one_add_sub`: The Mellin constant in eq:app-lindelof only; the Lindelöf asymptotic itself is not formalised. |
| `eq:app-lindelof` | 6321 | `K3Atoms.BetaMellin.integral_mellin_one_add_sub`, `K3Atoms.BetaMellin.integral_mellin_five_quarters` | K3Atoms.Mathlib.BetaMellin | `integral_mellin_one_add_sub`: The Mellin constant in eq:app-lindelof only; the Lindelöf asymptotic itself is not formalised.; `integral_mellin_five_quarters`: The Mellin constant in eq:app-lindelof only; the Lindelöf asymptotic itself is not formalised. |

### Route $\beta$: analytic continuation of the periods

| Reference | v3 line | Lean declaration(s) | Module | Caveat |
|---|---|---|---|---|
| l. 6341–6342 | 6341–6342 | `K3Atoms.StripContour.Zp_eq_exp`, `K3Atoms.StripContour.Zm_eq_exp` | K3Atoms.StripContour |  |

### The agreement

| Reference | v3 line | Lean declaration(s) | Module | Caveat |
|---|---|---|---|---|
| l. 6375–6377 | 6375–6377 | `K3Atoms.PeriodLink.hasDerivAt_Z0_b` | K3Atoms.PeriodLink | `hasDerivAt_Z0_b`: Partial derivative at the base point (the total differential is `hasFDerivAt_Z0`). `a, b` label the base point; no hypothesis `Q = x³ + ax + b`. |

### The symplectic constant

| Reference | v3 line | Lean declaration(s) | Module | Caveat |
|---|---|---|---|---|
| l. 6402–6406 | 6402–6406 | `K3Atoms.LegendreComplex.app_symp_cubic` | K3Atoms.LegendreComplex | `app_symp_cubic`: Explicit cycles (circles around two pairs of roots, a labelling with `λ ∈ domain`); that they form a symplectic basis of `H₁(E_{a,b})` is not formalised. Total differentials at the base point. Relabelling and transport along paths: `LegendreMonodromy.relabel_SL2`, `LegendreMonodromy.transport_cubic`. |
| l. 6404–6406 | 6404–6406 | `K3Atoms.LegendreComplex.app_symp_complex`, `K3Atoms.LegendrePeriods.app_symp_total`, `K3Atoms.PeriodLink.hasDerivAt_Z0_a`, `K3Atoms.PeriodLink.hasFDerivAt_Z0` | K3Atoms.LegendreComplex, K3Atoms.LegendrePeriods, K3Atoms.PeriodLink | `app_symp_complex`: Explicit cycles, roots labelled with `λ ∈ domain` (see `legendre_periods_complex`); at the base point; `a, b` label the base point (for the paper's family take `Q = x³ + ax + b`, as in `app_symp_cubic`).; `app_symp_total`: Real three-root locus (`Δ < 0`), explicit cycles, at the base point; `a, b` are base-point labels (translation invariant, no hypothesis `Q = x³ + ax + b`). Complex `(a, b)` with `Δ ≠ 0`: `LegendreComplex.app_symp_complex`, `app_symp_cubic`.; `hasDerivAt_Z0_a`: Partial derivative at the base point (the total differential is `hasFDerivAt_Z0`). `a, b` label the base point; no hypothesis `Q = x³ + ax + b`.; `hasFDerivAt_Z0`: At the base point `(a, b)` (the only point where `Z0`, built from a principal root, is claimed to be the period); `a, b` label the base point, no hypothesis `Q = x³ + ax + b`. |
| `eq:app-symp` | 6407 | `K3Atoms.GammaValues.beta_quarter_mul_beta_three_quarter`, `K3Atoms.LegendreComplex.legendre_periods_complex`, `K3Atoms.LegendreComplex.app_symp_complex`, `K3Atoms.LegendreComplex.app_symp_cubic`, `K3Atoms.LegendrePeriods.legendre_periods`, `K3Atoms.LegendrePeriods.app_symp`, `K3Atoms.LegendrePeriods.app_symp_total` | K3Atoms.GammaValues, K3Atoms.LegendreComplex, K3Atoms.LegendrePeriods | `legendre_periods_complex`: Explicit cycles (circles around `[e₁, e₂]` and `[e₂, e₃]`, branches normalised by one square root `σ` of `e₂ − e₁`), roots labelled so that `λ ∈ domain` (always possible: `exists_labelling`; another admissible labelling changes the period vectors by `SL₂(ℤ)`, `LegendreMonodromy.relabel_SL2`). Flipping the sign of one branch flips the sign, as in the paper's `±`; that the two circles form a symplectic basis of `H₁` is not formalised.; `app_symp_complex`: Explicit cycles, roots labelled with `λ ∈ domain` (see `legendre_periods_complex`); at the base point; `a, b` label the base point (for the paper's family take `Q = x³ + ax + b`, as in `app_symp_cubic`).; `app_symp_cubic`: Explicit cycles (circles around two pairs of roots, a labelling with `λ ∈ domain`); that they form a symplectic basis of `H₁(E_{a,b})` is not formalised. Total differentials at the base point. Relabelling and transport along paths: `LegendreMonodromy.relabel_SL2`, `LegendreMonodromy.transport_cubic`.; `legendre_periods`: Real three-root locus, explicit cycles (complex roots: `LegendreComplex.legendre_periods_complex`).; `app_symp`: Partial-derivative form (the total-differential form is `app_symp_total`); real three-root locus (complex roots: `LegendreComplex.app_symp_complex`); `a, b` are base-point labels (translation invariant, no hypothesis `Q = x³ + ax + b`).; `app_symp_total`: Real three-root locus (`Δ < 0`), explicit cycles, at the base point; `a, b` are base-point labels (translation invariant, no hypothesis `Q = x³ + ax + b`). Complex `(a, b)` with `Δ ≠ 0`: `LegendreComplex.app_symp_complex`, `app_symp_cubic`. |
| l. 6431–6433 | 6431–6433 | `K3Atoms.LegendreComplex.legendre_periods_complex`, `K3Atoms.LegendrePeriods.legendre_periods` | K3Atoms.LegendreComplex, K3Atoms.LegendrePeriods | `legendre_periods_complex`: Explicit cycles (circles around `[e₁, e₂]` and `[e₂, e₃]`, branches normalised by one square root `σ` of `e₂ − e₁`), roots labelled so that `λ ∈ domain` (always possible: `exists_labelling`; another admissible labelling changes the period vectors by `SL₂(ℤ)`, `LegendreMonodromy.relabel_SL2`). Flipping the sign of one branch flips the sign, as in the paper's `±`; that the two circles form a symplectic basis of `H₁` is not formalised.; `legendre_periods`: Real three-root locus, explicit cycles (complex roots: `LegendreComplex.legendre_periods_complex`). |
| l. 6433–6437 | 6433–6437 | `K3Atoms.LemniscaticPeriods.lemniscatic_periods` | K3Atoms.LemniscaticPeriods |  |
| l. 6434–6437 | 6434–6437 | `K3Atoms.LemniscaticPeriods.integral_beta_one`, `K3Atoms.LemniscaticPeriods.integral_beta_x`, `K3Atoms.LemniscaticPeriods.real_periods_lemniscatic` | K3Atoms.LemniscaticPeriods |  |
| l. 6437–6441 | 6437–6441 | `K3Atoms.LemniscaticPeriods.lemniscatic_cross_terms` | K3Atoms.LemniscaticPeriods |  |
| l. 6440–6443 | 6440–6443 | `K3Atoms.GammaValues.beta_quarter_mul_beta_three_quarter` | K3Atoms.GammaValues |  |
| l. 6441–6442 | 6441–6442 | `K3Atoms.LemniscaticPeriods.beta_identity_consistent` | K3Atoms.LemniscaticPeriods |  |
| l. 6441–6444 | 6441–6444 | `K3Atoms.LemniscaticPeriods.beta_identity_of_legendre` | K3Atoms.LemniscaticPeriods |  |

## Beyond the paper

| Lean declaration | Module | Related v3 passage | Caveat |
|---|---|---|---|
| `K3Atoms.BesselK0Gap.arc_integral` | K3Atoms.BesselK0Gap | cf. `lem:gap-monotone`, l. 1378 |  |
| `K3Atoms.BesselK0Gap.exists_gap` | K3Atoms.BesselK0Gap | cf. `lem:gap-monotone`, l. 1378 |  |
| `K3Atoms.BesselK0Gap.exists_gap_lift` | K3Atoms.BesselK0Gap | cf. `lem:gap-monotone`, l. 1378 |  |
| `K3Atoms.BesselK0Gap.exists_lift` | K3Atoms.BesselK0Gap | cf. `lem:gap-monotone`, l. 1378 |  |
| `K3Atoms.BesselK0Gap.exists_norm_gapS_sub_one_le` | K3Atoms.BesselK0Gap | cf. `lem:gap-monotone`, l. 1378 |  |
| `K3Atoms.BesselK0Gap.exists_tendsto_sub_of_tendsto_exp` | K3Atoms.BesselK0Gap | cf. `lem:gap-monotone`, l. 1378 |  |
| `K3Atoms.BesselK0Gap.gapRho` | K3Atoms.BesselK0Gap | cf. `lem:gap-monotone`, l. 1378 |  |
| `K3Atoms.BesselK0Gap.gapS` | K3Atoms.BesselK0Gap | cf. `lem:gap-monotone`, l. 1378 |  |
| `K3Atoms.BesselK0Gap.gap_sub_eq_besselK₀` | K3Atoms.BesselK0Gap | cf. `lem:gap-monotone`, l. 1378 |  |
| `K3Atoms.BesselK0Gap.rect_relation` | K3Atoms.BesselK0Gap | cf. `lem:gap-monotone`, l. 1378 |  |
| `K3Atoms.BesselK0Input.continuousOn_gapF` | K3Atoms.BesselK0Input | cf. `lem:gap-monotone`, l. 1378 |  |
| `K3Atoms.BesselK0Input.continuousOn_gapF'` | K3Atoms.BesselK0Input | cf. `lem:gap-monotone`, l. 1378 |  |
| `K3Atoms.BesselK0Input.gapF` | K3Atoms.BesselK0Input | cf. `lem:gap-monotone`, l. 1378 |  |
| `K3Atoms.BesselK0Input.gapF_asymp` | K3Atoms.BesselK0Input | cf. `lem:gap-monotone`, l. 1378 |  |
| `K3Atoms.BesselK0Input.gapF_eq` | K3Atoms.BesselK0Input | cf. `lem:gap-monotone`, l. 1378 |  |
| `K3Atoms.GapMonotone.K0Input.ofBessel` | K3Atoms.BesselK0Input | cf. `lem:gap-monotone`, l. 1378 |  |
| `K3Atoms.CYIndec.cy_indec_of_domain` | K3Atoms.CYIndec | cf. `lem:CY-indec`, l. 2245 |  |
| `K3Atoms.CYIndec.toyA2_not_orthogonal` | K3Atoms.CYIndec | cf. l. 2256–2262 |  |
| `K3Atoms.CYIndec.toyA2_not_serre` | K3Atoms.CYIndec | cf. l. 2256–2262 |  |
| `K3Atoms.CYIndec.toyPt_cy_indec` | K3Atoms.CYIndec | cf. `lem:CY-indec`, l. 2245 |  |
| `K3Atoms.DetJumps.DetJumpData.ConjJumpsAt.exp` | K3Atoms.ConjJumps | cf. `conj:jumps`, l. 5869 |  |
| `K3Atoms.DetJumps.DetJumpData.ConjJumpsExpAt` | K3Atoms.ConjJumps | cf. `conj:jumps`, l. 5869 |  |
| `K3Atoms.DetJumps.DetJumpData.GenericAt` | K3Atoms.ConjJumps | cf. `conj:jumps`, l. 5869 |  |
| `K3Atoms.DetJumps.DetJumpData.activeClasses_rhs_eq_of_forall` | K3Atoms.ConjJumps | cf. `conj:jumps`, l. 5869 |  |
| `K3Atoms.DetJumps.DetJumpData.conjJumps_iff_of_generic` | K3Atoms.ConjJumps | cf. `conj:jumps`, l. 5869 |  |
| `K3Atoms.DetJumps.DetJumpData.supersededRHS` | K3Atoms.ConjJumps | cf. `conj:jumps`, l. 5869 |  |
| `K3Atoms.DetJumps.DetJumpData.supersededRHS_eq_half` | K3Atoms.ConjJumps | cf. `conj:jumps`, l. 5869 |  |
| `K3Atoms.DetJumps.DetJumpData.superseded_inconsistent` | K3Atoms.ConjJumps | cf. `conj:jumps`, l. 5869 |  |
| `K3Atoms.DetJumps.jumpToy` | K3Atoms.ConjJumps | cf. `conj:jumps`, l. 5869 |  |
| `K3Atoms.DetJumps.jumpToy_conj` | K3Atoms.ConjJumps | cf. `conj:jumps`, l. 5869 |  |
| `K3Atoms.DetJumps.toyData'_not_conj` | K3Atoms.ConjJumps | cf. `conj:jumps`, l. 5869 |  |
| `K3Atoms.DetJumps.toyData_conj` | K3Atoms.ConjJumps | cf. `conj:jumps`, l. 5869 |  |
| `K3Atoms.CubicKTheory.FL_eq` | K3Atoms.CubicKTheory | cf. l. 3948–3949 |  |
| `K3Atoms.CubicKTheory.PL_eq` | K3Atoms.CubicKTheory | cf. l. 3974–3976 |  |
| `K3Atoms.CubicKTheory.chOL_spec` | K3Atoms.CubicKTheory | — |  |
| `K3Atoms.CubicKTheory.chi_xi_O1` | K3Atoms.CubicKTheory | cf. l. 3921–3924 |  |
| `K3Atoms.CubicKTheory.iotaO_eq` | K3Atoms.CubicKTheory | cf. l. 3931–3934 |  |
| `K3Atoms.CubicKTheory.iotaO_mem` | K3Atoms.CubicKTheory | cf. l. 3931–3934 |  |
| `K3Atoms.CubicKTheory.lam1` | K3Atoms.CubicKTheory | cf. l. 2655–2657 |  |
| `K3Atoms.CubicKTheory.lam1_eq` | K3Atoms.CubicKTheory | cf. l. 2655–2657 |  |
| `K3Atoms.CubicKTheory.lam2` | K3Atoms.CubicKTheory | cf. l. 2655–2657 |  |
| `K3Atoms.CubicKTheory.lam2_eq` | K3Atoms.CubicKTheory | cf. l. 2655–2657 |  |
| `K3Atoms.CubicKTheory.lam_mem` | K3Atoms.CubicKTheory | cf. l. 2655–2657 |  |
| `K3Atoms.CubicKTheory.todd4` | K3Atoms.CubicKTheory | — |  |
| `K3Atoms.CubicKTheory.todd4_spec` | K3Atoms.CubicKTheory | — |  |
| `K3Atoms.DetAmbiguity.analyticOrderNatAt_eq` | K3Atoms.DetAmbiguity | cf. l. 4802–4804 |  |
| `K3Atoms.DetAmbiguity.det_ambiguity_of_lt` | K3Atoms.DetAmbiguity | cf. `lem:det-ambiguity`, l. 4791 |  |
| `K3Atoms.DetAmbiguity.exists_hadamard` | K3Atoms.DetAmbiguity | cf. l. 4803–4806 |  |
| `K3Atoms.DetTwoRay.threeArc_continuous_at_seams` | K3Atoms.DetTwoRay | cf. `eq:det-threearc`, l. 5209 |  |
| `K3Atoms.DetTwoRay.twoRayProduct_eq_mul` | K3Atoms.DetTwoRay | cf. `lem:det-tworay`, l. 5203; l. 5234 |  |
| `K3Atoms.DualSlicing.Slicing.dual_PI` | K3Atoms.DualSlicing | cf. l. 3558–3559 |  |
| `K3Atoms.DualSlicing.Slicing.dual_dual_P` | K3Atoms.DualSlicing | cf. l. 3539–3541 |  |
| `K3Atoms.DualSlicing.Slicing.dual_dual_Z` | K3Atoms.DualSlicing | cf. l. 3539–3541 |  |
| `K3Atoms.DualSlicing.toyDuality` | K3Atoms.DualSlicing | cf. `prop:dual-geometric`, l. 3517 |  |
| `K3Atoms.DualSlicing.toySlicing` | K3Atoms.DualSlicing | cf. `prop:dual-geometric`, l. 3517 |  |
| `K3Atoms.DualSlicing.toy_dual_geometric` | K3Atoms.DualSlicing | cf. `prop:dual-geometric`, l. 3517 |  |
| `K3Atoms.DualSlicing.toy_pt_stable` | K3Atoms.DualSlicing | cf. `prop:dual-geometric`, l. 3517 |  |
| `K3Atoms.ExtExceptional.extExceptional_all_windows_iff` | K3Atoms.ExtExceptional | cf. l. 921–926 |  |
| `K3Atoms.ExtExceptional.extExceptional_heartShift_iff` | K3Atoms.ExtExceptional | cf. l. 921–926 |  |
| `K3Atoms.GluedGeometric.toyTwoBlock` | K3Atoms.GluedGeometric | cf. `lem:glued-geometric`, l. 3771 |  |
| `K3Atoms.GluedGeometric.toy_glued_geometric` | K3Atoms.GluedGeometric | cf. `lem:glued-geometric`, l. 3771 |  |
| `K3Atoms.GluedGeometric.toy_hyp` | K3Atoms.GluedGeometric | cf. `lem:glued-geometric`, l. 3771 |  |
| `K3Atoms.Gluing.toyEntryGlue` | K3Atoms.Gluing | cf. `prop:entry-criterion`, l. 1209 |  |
| `K3Atoms.Gluing.toyEntry_criterion` | K3Atoms.Gluing | cf. `prop:entry-criterion`, l. 1209 |  |
| `K3Atoms.Gluing.toyEntry_not_orthHyp` | K3Atoms.Gluing | cf. `prop:entry-criterion`, l. 1209 |  |
| `K3Atoms.Gluing.toyEntry_path_orthHyp` | K3Atoms.Gluing | cf. `thm:entry`, l. 3192 |  |
| `K3Atoms.Gluing.toyHeart` | K3Atoms.Gluing | cf. `lem:orth`, l. 1154 |  |
| `K3Atoms.Gluing.toyHeartExt` | K3Atoms.Gluing | cf. `prop:entry-criterion`, l. 1209 |  |
| `K3Atoms.Gluing.toyHeartProj` | K3Atoms.Gluing | cf. l. 3409–3411 |  |
| `K3Atoms.Gluing.toySerreRotation` | K3Atoms.Gluing | cf. `lem:serre-rotation`, l. 3488 |  |
| `K3Atoms.HWKB.WKBLead` | K3Atoms.HWKB | cf. l. 4534–4544; `prop:det-log2`, l. 5496 | weaker than v3's (H_WKB) (all orders, uniformly in a closed sector): leading order on the positive axis only. v3 proves Prop. `prop:det-log2` from the all-orders form; the leading-order form suffices. |
| `K3Atoms.HWKB.HypWKB.exp_w_eq` | K3Atoms.HWKBConsequences | cf. l. 5519–5522 |  |
| `K3Atoms.HWKB.HypWKB.wronskian_eq` | K3Atoms.HWKBConsequences | cf. l. 5519–5522 |  |
| `K3Atoms.HWKB.WKBLead.exp_w_eq` | K3Atoms.HWKBConsequences | cf. l. 5519–5522 |  |
| `K3Atoms.HWKB.WKBLead.wronskian_eq` | K3Atoms.HWKBConsequences | cf. l. 5519–5522 |  |
| `K3Atoms.KrzSelection.Gx_checks` | K3Atoms.KrzSelection | cf. l. 3460–3467 |  |
| `K3Atoms.KrzSelection.Kx_checks` | K3Atoms.KrzSelection | cf. l. 3460–3467 |  |
| `K3Atoms.KrzSelection.chi_O_table` | K3Atoms.KrzSelection | cf. l. 3420–3423 |  |
| `K3Atoms.KrzSelection.gram_Ku` | K3Atoms.KrzSelection | cf. l. 2741–2745 |  |
| `K3Atoms.KrzSelection.kb_mem` | K3Atoms.KrzSelection | cf. l. 2741–2745 |  |
| `K3Atoms.KrzSelection.ku_amb_eq` | K3Atoms.KrzSelection | cf. l. 2741–2745 |  |
| `K3Atoms.KrzSelection.toddY` | K3Atoms.KrzSelection | cf. l. 3420–3423 |  |
| `K3Atoms.KrzSelection.todd_Y_spec` | K3Atoms.KrzSelection | cf. l. 3420–3423 |  |
| `K3Atoms.KrzSelection.toy` | K3Atoms.KrzSelection | cf. `prop:krz-selection`, l. 3366 |  |
| `K3Atoms.KrzSelection.toy1_kuzGlued` | K3Atoms.KrzSelection | cf. `prop:krz-selection`, l. 3366 |  |
| `K3Atoms.KrzSelection.toy4` | K3Atoms.KrzSelection | cf. `prop:krz-selection`, l. 3366 |  |
| `K3Atoms.KrzSelection.toy4_hyps` | K3Atoms.KrzSelection | cf. `prop:krz-selection`, l. 3366 |  |
| `K3Atoms.KrzSelection.toy4_krz_selection` | K3Atoms.KrzSelection | cf. `prop:krz-selection`, l. 3366 |  |
| `K3Atoms.KunnethTables.collection_K0_basis` | K3Atoms.KunnethTables | cf. `lem:ext`, l. 1629 | K-theoretic consequence only: fullness (the four objects generate `D^b(ℙ¹ × ℙ¹)` as a triangulated category) is not formalised; `K₀(ℙ¹ × ℙ¹) ≅ ℤ⁴` via these coordinates is the classical input of `P1Classes`. |
| `K3Atoms.LegendreComplex.F` | K3Atoms.LegendreComplex | cf. `eq:app-symp`, l. 6407 |  |
| `K3Atoms.LegendreComplex.G` | K3Atoms.LegendreComplex | cf. `eq:app-symp`, l. 6407 |  |
| `K3Atoms.LegendreComplex.Lfun_eq_two` | K3Atoms.LegendreComplex | cf. `eq:app-symp`, l. 6407 |  |
| `K3Atoms.LegendreComplex.Lfun_two` | K3Atoms.LegendreComplex | cf. `eq:app-symp`, l. 6407 |  |
| `K3Atoms.LegendreComplex.PairCycle` | K3Atoms.LegendreComplex | cf. l. 6402–6406 |  |
| `K3Atoms.LegendreComplex.PairCycle.branch` | K3Atoms.LegendreComplex | cf. l. 6402–6406 |  |
| `K3Atoms.LegendreComplex.PairCycle.circle` | K3Atoms.LegendreComplex | cf. l. 6402–6406 |  |
| `K3Atoms.LegendreComplex.PairCycle.perA_eq` | K3Atoms.LegendreComplex | cf. l. 6402–6406 |  |
| `K3Atoms.LegendreComplex.PairCycle.perB_eq` | K3Atoms.LegendreComplex | cf. l. 6402–6406 |  |
| `K3Atoms.LegendreComplex.combination_eq_Lfun` | K3Atoms.LegendreComplex | cf. `eq:app-symp`, l. 6407 |  |
| `K3Atoms.LegendreComplex.cubic_roots` | K3Atoms.LegendreComplex | cf. l. 6402–6406 |  |
| `K3Atoms.LegendreComplex.domain` | K3Atoms.LegendreComplex | cf. `eq:app-symp`, l. 6407 |  |
| `K3Atoms.LegendreComplex.exists_labelling` | K3Atoms.LegendreComplex | cf. `eq:app-symp`, l. 6407 |  |
| `K3Atoms.LegendreComplex.hasDerivAt_Lfun` | K3Atoms.LegendreComplex | cf. `eq:app-symp`, l. 6407 |  |
| `K3Atoms.LegendreComplex.pairA` | K3Atoms.LegendreComplex | cf. l. 6402–6406 |  |
| `K3Atoms.LegendreComplex.pairB` | K3Atoms.LegendreComplex | cf. l. 6402–6406 |  |
| `K3Atoms.LegendreComplex.pf_F` | K3Atoms.LegendreComplex | cf. `eq:app-symp`, l. 6407 |  |
| `K3Atoms.LegendreComplex.pf_G` | K3Atoms.LegendreComplex | cf. `eq:app-symp`, l. 6407 |  |
| `K3Atoms.LegendreComplex.PairCycle.eval_endpoints` | K3Atoms.LegendreMonodromy | cf. l. 6402–6406 |  |
| `K3Atoms.LegendreComplex.PairCycle.one_lt_norm_of_root` | K3Atoms.LegendreMonodromy | cf. l. 6402–6406 |  |
| `K3Atoms.LegendreComplex.PairCycle.periods` | K3Atoms.LegendreMonodromy | cf. l. 6402–6406 |  |
| `K3Atoms.LegendreComplex.PairCycle.periods_eq_or_neg` | K3Atoms.LegendreMonodromy | cf. l. 6402–6406 |  |
| `K3Atoms.LegendreMonodromy.F_neg` | K3Atoms.LegendreMonodromy | cf. l. 6402–6406 |  |
| `K3Atoms.LegendreMonodromy.G_neg` | K3Atoms.LegendreMonodromy | cf. l. 6402–6406 |  |
| `K3Atoms.LegendreMonodromy.IsPeriodBasis` | K3Atoms.LegendreMonodromy | cf. `eq:app-symp`, l. 6407 |  |
| `K3Atoms.LegendreMonodromy.IsPeriodBasis.exists_eq_basisAct` | K3Atoms.LegendreMonodromy | cf. `eq:app-symp`, l. 6407 |  |
| `K3Atoms.LegendreMonodromy.IsPeriodBasis.legendreForm_eq` | K3Atoms.LegendreMonodromy | cf. `eq:app-symp`, l. 6407 |  |
| `K3Atoms.LegendreMonodromy.basisAct` | K3Atoms.LegendreMonodromy | cf. `eq:app-symp`, l. 6407 |  |
| `K3Atoms.LegendreMonodromy.continuousAt_basisFormula` | K3Atoms.LegendreMonodromy | cf. l. 6402–6406 |  |
| `K3Atoms.LegendreMonodromy.example_loop` | K3Atoms.LegendreMonodromy | cf. `eq:app-symp`, l. 6407 |  |
| `K3Atoms.LegendreMonodromy.exists_SL2_of_int` | K3Atoms.LegendreMonodromy | cf. `eq:app-symp`, l. 6407 |  |
| `K3Atoms.LegendreMonodromy.exists_SL2_of_legendreForm` | K3Atoms.LegendreMonodromy | cf. `eq:app-symp`, l. 6407 |  |
| `K3Atoms.LegendreMonodromy.exists_isPeriodBasis` | K3Atoms.LegendreMonodromy | cf. `eq:app-symp`, l. 6407 |  |
| `K3Atoms.LegendreMonodromy.exists_perm_mem_domain` | K3Atoms.LegendreMonodromy | cf. `eq:app-symp`, l. 6407 |  |
| `K3Atoms.LegendreMonodromy.exists_roots_of_pairCycle` | K3Atoms.LegendreMonodromy | cf. l. 6402–6406 |  |
| `K3Atoms.LegendreMonodromy.isPeriodBasis_pair` | K3Atoms.LegendreMonodromy | cf. `eq:app-symp`, l. 6407 |  |
| `K3Atoms.LegendreMonodromy.legendreForm` | K3Atoms.LegendreMonodromy | cf. `eq:app-symp`, l. 6407 |  |
| `K3Atoms.LegendreMonodromy.legendreForm_adjacent` | K3Atoms.LegendreMonodromy | cf. `eq:app-symp`, l. 6407 |  |
| `K3Atoms.LegendreMonodromy.legendreForm_basisAct` | K3Atoms.LegendreMonodromy | cf. `eq:app-symp`, l. 6407 |  |
| `K3Atoms.LegendreMonodromy.legendreForm_trichotomy` | K3Atoms.LegendreMonodromy | cf. `eq:app-symp`, l. 6407 |  |
| `K3Atoms.LegendreMonodromy.relabel_SL2` | K3Atoms.LegendreMonodromy | cf. `eq:app-symp`, l. 6407; l. 6431–6433 | At the level of periods of the explicit circles (not of homology classes); the matrix entries are `0, ±1` (Legendre combinations divided by `−8πi`). |
| `K3Atoms.LegendreMonodromy.transport` | K3Atoms.LegendreMonodromy | cf. `eq:app-symp`, l. 6407; l. 6402–6406 | Periods of explicit circles (not homology classes); the path of roots is an input (no lifting of paths in `(a, b)`-space); uniqueness of the transported basis is not stated. |
| `K3Atoms.LegendreMonodromy.transport_cubic` | K3Atoms.LegendreMonodromy | cf. `eq:app-symp`, l. 6407; l. 6402–6406 | The continuous root labelling is a hypothesis (lifting a path in `{Δ ≠ 0}` to the roots is not formalised); periods of explicit circles, not homology classes. |
| `K3Atoms.LegendrePeriods.legendre_real_periods` | K3Atoms.LegendrePeriods | cf. `eq:app-symp`, l. 6407; l. 6441–6444 |  |
| `K3Atoms.LevinAbel.log_norm_rayProduct_eq_integral` | K3Atoms.LevinAbel | cf. `lem:det-tworay`, l. 5203; l. 5226–5232 |  |
| `K3Atoms.LevinAbel.log_norm_rayProduct_eq_tsum` | K3Atoms.LevinAbel | cf. `lem:det-tworay`, l. 5203; l. 5226–5232 |  |
| `K3Atoms.DetTwoRay.RegularDensity.summable_inv_sq` | K3Atoms.LevinGrowth | cf. `lem:det-tworay`, l. 5203 |  |
| `K3Atoms.DetTwoRay.differentiable_rayProduct` | K3Atoms.LevinGrowth | cf. `lem:det-tworay`, l. 5203 |  |
| `K3Atoms.DetTwoRay.isCRG_const` | K3Atoms.LevinGrowth | cf. `lem:det-tworay`, l. 5203 |  |
| `K3Atoms.DetTwoRay.isCRG_one` | K3Atoms.LevinGrowth | cf. `lem:det-tworay`, l. 5203 |  |
| `K3Atoms.DetTwoRay.rayIndicator_eq_mul_integral` | K3Atoms.LevinGrowth | cf. `lem:det-tworay`, l. 5203; l. 5226–5234 |  |
| `K3Atoms.LevinIntegrals.integral_log_norm_weierstrassFactor_one_mul_rpow` | K3Atoms.LevinIntegrals | cf. `lem:det-tworay`, l. 5203; l. 5226–5234 |  |
| `K3Atoms.LevinSingleRay.indicator_rayProduct` | K3Atoms.LevinSingleRay | cf. `lem:det-tworay`, l. 5203; l. 5226–5232 |  |
| `K3Atoms.LevinSingleRay.tendstoUniformlyOn_log_norm_rayProduct` | K3Atoms.LevinSingleRay | cf. `lem:det-tworay`, l. 5203; l. 5226–5232 |  |
| `K3Atoms.LevinSingleRay.tendsto_log_norm_rayProduct` | K3Atoms.LevinSingleRay | cf. `lem:det-tworay`, l. 5203; l. 5226–5232 |  |
| `K3Atoms.BetaMellin.betaIntegral_mul_betaIntegral_half` | K3Atoms.Mathlib.BetaMellin | cf. l. 6441–6442 |  |
| `K3Atoms.BetaMellin.integral_cpow_mul_one_sub_rpow` | K3Atoms.Mathlib.BetaMellin | cf. l. 6434–6437 |  |
| `K3Atoms.CircleReflect.integral_comp_neg` | K3Atoms.Mathlib.CircleReflect | cf. `eq:app-symp`, l. 6407 |  |
| `K3Atoms.CircleReflect.integral_comp_reflect` | K3Atoms.Mathlib.CircleReflect | cf. `eq:app-symp`, l. 6407 |  |
| `K3Atoms.CircleReflect.integral_neg` | K3Atoms.Mathlib.CircleReflect | cf. `eq:app-symp`, l. 6407 |  |
| `K3Atoms.EllipticLegendre.legendre_relation` | K3Atoms.Mathlib.EllipticLegendre | cf. l. 5673–5676; l. 6441–6444 |  |
| `K3Atoms.PathTransport.exists_continuous_pow_eq` | K3Atoms.Mathlib.PathTransport | cf. `eq:app-symp`, l. 6407 |  |
| `K3Atoms.PathTransport.exists_continuous_section` | K3Atoms.Mathlib.PathTransport | cf. `eq:app-symp`, l. 6407 |  |
| `K3Atoms.NaturalSOD.betti` | K3Atoms.NaturalSOD | cf. l. 2213–2220 |  |
| `K3Atoms.NaturalSOD.FourfoldData.model` | K3Atoms.NaturalSODModel | cf. `prop:natural-sod`, l. 2490 | `gch` is `ch` without the Gamma class, and `Ku` is the numerical lattice `⟨O, O(1), O(2)⟩^⊥`; objects are classes, not complexes. |
| `K3Atoms.NaturalSOD.Model.Gen` | K3Atoms.NaturalSODModel | cf. `prop:natural-sod`, l. 2490 |  |
| `K3Atoms.NaturalSOD.Model.ch` | K3Atoms.NaturalSODModel | cf. `prop:natural-sod`, l. 2490 |  |
| `K3Atoms.NaturalSOD.Model.ch_lam1` | K3Atoms.NaturalSODModel | cf. `prop:natural-sod`, l. 2490 |  |
| `K3Atoms.NaturalSOD.Model.ch_lam2` | K3Atoms.NaturalSODModel | cf. `prop:natural-sod`, l. 2490 |  |
| `K3Atoms.NaturalSOD.Model.chiB` | K3Atoms.NaturalSODModel | cf. `prop:natural-sod`, l. 2490 |  |
| `K3Atoms.NaturalSOD.Model.chiGen` | K3Atoms.NaturalSODModel | cf. `prop:natural-sod`, l. 2490 |  |
| `K3Atoms.NaturalSOD.Model.chiGen_cast` | K3Atoms.NaturalSODModel | cf. `prop:natural-sod`, l. 2490 |  |
| `K3Atoms.NaturalSOD.Model.chi_cast` | K3Atoms.NaturalSODModel | cf. `prop:natural-sod`, l. 2490 |  |
| `K3Atoms.NaturalSOD.Model.ku_lam1` | K3Atoms.NaturalSODModel | cf. `prop:natural-sod`, l. 2490 |  |
| `K3Atoms.NaturalSOD.Model.ku_lam2` | K3Atoms.NaturalSODModel | cf. `prop:natural-sod`, l. 2490 |  |
| `K3Atoms.NaturalSOD.Model.pairC` | K3Atoms.NaturalSODModel | cf. `prop:natural-sod`, l. 2490 |  |
| `K3Atoms.NaturalSOD.canonicalSectors` | K3Atoms.NaturalSODModel | cf. `prop:natural-sod`, l. 2490 |  |
| `K3Atoms.NaturalSOD.chi4_expand` | K3Atoms.NaturalSODModel | cf. `prop:natural-sod`, l. 2490 |  |
| `K3Atoms.NaturalSOD.natural_sod_two_consistent` | K3Atoms.NaturalSODModel | cf. `prop:natural-sod`, l. 2490 |  |
| `K3Atoms.NaturalSOD.secA` | K3Atoms.NaturalSODModel | cf. `prop:natural-sod`, l. 2490 |  |
| `K3Atoms.NaturalTail.eq_of_int_valued` | K3Atoms.NaturalTail | cf. `prop:natural-tail`, l. 3049 |  |
| `K3Atoms.Pentagon.pentagon_fails_reversed` | K3Atoms.Pentagon | cf. `eq:pentagon`, l. 4153 |  |
| `K3Atoms.Pentagon.pentagon_fails_untwisted` | K3Atoms.Pentagon | cf. `eq:pentagon`, l. 4153 |  |
| `K3Atoms.RealPeriods.CycleData.circle_collapse` | K3Atoms.PeriodLink | cf. l. 4596–4602 |  |
| `K3Atoms.PhaseAlignment.aligned_not_even_example` | K3Atoms.PhaseAlignment | cf. l. 1060–1064 |  |
| `K3Atoms.PhaseAlignment.flicker_next` | K3Atoms.PhaseAlignment | cf. l. 6261–6266 |  |
| `K3Atoms.ProdResonance.example_resonance` | K3Atoms.ProdResonance | cf. `prop:prod-entry`, l. 1913 |  |
| `K3Atoms.QcPerturb.Gluing.HLJRPath.toQcPerturbData` | K3Atoms.QcPerturb | cf. `lem:qc-perturb`, l. 3010 |  |
| `K3Atoms.QuasiConvergence.Profile` | K3Atoms.QuasiConvergence | cf. `lem:qc-perturb`, l. 3010 |  |
| `K3Atoms.QuasiConvergence.Profile.Close.symm` | K3Atoms.QuasiConvergence | cf. `lem:qc-perturb`, l. 3010 |  |
| `K3Atoms.QuasiConvergence.Profile.Separated` | K3Atoms.QuasiConvergence | cf. `lem:qc-perturb`, l. 3010 |  |
| `K3Atoms.QuasiConvergence.Tower` | K3Atoms.QuasiConvergence | cf. `lem:qc-perturb`, l. 3010 |  |
| `K3Atoms.QuasiConvergence.close_withPhase` | K3Atoms.QuasiConvergence | cf. `lem:qc-perturb`, l. 3010 |  |
| `K3Atoms.QuasiConvergence.eventually_Z_ne_zero` | K3Atoms.QuasiConvergence | cf. `lem:qc-perturb`, l. 3010 |  |
| `K3Atoms.QuasiConvergence.norm_squash_sub_le` | K3Atoms.QuasiConvergence | cf. `lem:qc-perturb`, l. 3010 |  |
| `K3Atoms.RealPeriods.CycleData.period_ne_zero` | K3Atoms.RealPeriods | cf. l. 4596–4602 |  |
| `K3Atoms.RealPeriods.CycleData.re_period_pos` | K3Atoms.RealPeriods | cf. l. 4596–4602 |  |
| `K3Atoms.RealPeriods.periodA_re_pos` | K3Atoms.RealPeriods | cf. l. 4596–4602 |  |
| `K3Atoms.RealPeriods.periodB_im_pos` | K3Atoms.RealPeriods | cf. l. 4596–4602 |  |
| `K3Atoms.Reduction.Geometric` | K3Atoms.Reduction | cf. `cor:fourfold-reduction`, l. 3605 |  |
| `K3Atoms.Reduction.IsStable` | K3Atoms.Reduction | cf. `lem:serre-rotation`, l. 3488 |  |
| `K3Atoms.Reduction.isStable_shift_iff` | K3Atoms.Reduction | cf. `cor:fourfold-reduction`, l. 3605 |  |
| `K3Atoms.Reduction.isStable_slicing_shift_iff` | K3Atoms.Reduction | cf. `lem:serre-rotation`, l. 3488 |  |
| `K3Atoms.RotationSymmetry.GradedData.exp_mulVec_of_mulVec_eq_zero` | K3Atoms.RotationSymmetry | cf. `lem:z3-symmetry`, l. 2399 |  |
| `K3Atoms.RotationSymmetry.GradedData.iota_mul_iotaInv` | K3Atoms.RotationSymmetry | cf. `lem:z3-symmetry`, l. 2399 |  |
| `K3Atoms.Sectoriality.toyModel` | K3Atoms.Sectoriality | cf. l. 1065–1070 |  |
| `K3Atoms.Sectoriality.toyModel_not_oldSectorial` | K3Atoms.Sectoriality | cf. l. 1066–1070 |  |
| `K3Atoms.Sectoriality.toyModel_sectorial` | K3Atoms.Sectoriality | cf. `def:sectorial`, l. 1050 |  |
| `K3Atoms.Sectoriality.toyModel_splitSectorial` | K3Atoms.Sectoriality | cf. `def:sectorial`, l. 1050 |  |
| `K3Atoms.SectorialityLemma.toySect` | K3Atoms.SectorialityLemma | cf. `lem:sectoriality`, l. 1095 |  |
| `K3Atoms.SectorialityLemma.toySectData` | K3Atoms.SectorialityLemma | cf. `lem:sectoriality`, l. 1095 |  |
| `K3Atoms.SectorialityLemma.toySect_not_sectorial` | K3Atoms.SectorialityLemma | cf. l. 1060–1064 |  |
| `K3Atoms.SectorialityLemma.toySect_sectorial` | K3Atoms.SectorialityLemma | cf. `lem:sectoriality`, l. 1095 |  |
| `K3Atoms.SectorialityLemma.toySect_separated` | K3Atoms.SectorialityLemma | cf. `lem:sectoriality`, l. 1095 |  |
| `K3Atoms.SplittingTaylor.splitting_wrong_cubic` | K3Atoms.SplittingTaylor | cf. l. 6205–6210 |  |
| `K3Atoms.SplittingTaylor.taylor3v2` | K3Atoms.SplittingTaylor | cf. l. 6205–6210 |  |
| `K3Atoms.UniformSplitting.GapNeOne` | K3Atoms.UniformSplitting | cf. l. 1371–1374 |  |
| `K3Atoms.UniformSplitting.SplitModel` | K3Atoms.UniformSplitting | cf. `lem:P1-extent`, l. 1347; `lem:prod-extent`, l. 1868 |  |
| `K3Atoms.UniformSplitting.ext1_ne_zero_of_gap_one` | K3Atoms.UniformSplitting | cf. l. 1497–1501 |  |
| `K3Atoms.UniformSplitting.toy_prod_splitSectorial` | K3Atoms.UniformSplitting | cf. `lem:prod-extent`, l. 1868 |  |
| `K3Atoms.VorosContinuation.zetaContinuationOfExpansion` | K3Atoms.VorosContinuation | cf. l. 4830–4835 |  |
| `K3Atoms.VorosDictionary.mellin_dictionary` | K3Atoms.VorosDictionary | cf. l. 4830–4838 |  |
| `K3Atoms.VorosDictionary.voros_dictionary_fintype` | K3Atoms.VorosDictionary | cf. l. 4830–4838 |  |
| `K3Atoms.VorosExample.exContinuation` | K3Atoms.VorosExample | cf. l. 4830–4838 |  |
| `K3Atoms.VorosExample.exZero_zeta` | K3Atoms.VorosExample | cf. `eq:det-zeta-refl`, l. 5408 |  |
| `K3Atoms.VorosExample.exZeta_zero` | K3Atoms.VorosExample | cf. `eq:det-zeta0`, l. 4835 |  |
| `K3Atoms.VorosExample.exists_zetaContinuation_exZero` | K3Atoms.VorosExampleShift | cf. l. 4830–4838 |  |
| `K3Atoms.VorosExample.isLittleO_logCanonProd_exZero` | K3Atoms.VorosExampleShift | cf. l. 4830–4838 |  |
| `K3Atoms.VorosExample.voros_dictionary_exZero` | K3Atoms.VorosExampleShift | cf. l. 4830–4838 |  |
| `K3Atoms.VorosExample.exDet_zero_ne_sibuya` | K3Atoms.VorosExampleWKB | cf. `prop:det-log2`, l. 5496; `cor:det-golden`, l. 5543 |  |
| `K3Atoms.VorosExample.voros_of_wkb_exDet` | K3Atoms.VorosExampleWKB | cf. `prop:det-log2`, l. 5496 |  |
| `K3Atoms.VorosKernel.exp_voroKernel` | K3Atoms.VorosKernel | cf. `eq:det-zetanorm`, l. 4850 |  |
| `K3Atoms.VorosKernel.integral_voroKernel_div_mul_cpow` | K3Atoms.VorosKernel | cf. `eq:det-zetanorm`, l. 4850; l. 4829–4835 |  |
| `K3Atoms.VorosKernel.voroKernel` | K3Atoms.VorosKernel | cf. `eq:det-zetanorm`, l. 4850 |  |
| `K3Atoms.VorosMellin.CanonExpansion` | K3Atoms.VorosMellin | cf. l. 4830–4838 |  |
| `K3Atoms.VorosMellin.CanonExpansion.canonCont_eq_integral` | K3Atoms.VorosMellin | cf. l. 4830–4838 |  |
| `K3Atoms.VorosMellin.CanonExpansion.differentiableAt_canonCont` | K3Atoms.VorosMellin | cf. l. 4830–4838 |  |
| `K3Atoms.VorosMellin.CanonExpansion.differentiableOn_canonCont` | K3Atoms.VorosMellin | cf. l. 4830–4838 |  |
| `K3Atoms.VorosMellin.CanonExpansion.tendsto_mul_canonCont_sub_one` | K3Atoms.VorosMellin | cf. l. 5534–5537 |  |
| `K3Atoms.VorosMellin.CanonExpansion.tendsto_mul_canonCont_sub_zero` | K3Atoms.VorosMellin | cf. l. 5534–5537 |  |
| `K3Atoms.VorosMellin.CanonExpansion.tendsto_sq_mul_canonCont_one` | K3Atoms.VorosMellin | cf. l. 5534–5537 |  |
| `K3Atoms.VorosMellin.CanonExpansion.tendsto_sq_mul_canonCont_zero` | K3Atoms.VorosMellin | cf. `eq:det-zeta0`, l. 4835 |  |
| `K3Atoms.VorosMellin.canonCont` | K3Atoms.VorosMellin | cf. l. 4830–4838 |  |
| `K3Atoms.VorosMellin.canonPoles` | K3Atoms.VorosMellin | cf. l. 4830–4838 |  |
| `K3Atoms.VorosMellin.integral_canonTerms_mul_cpow` | K3Atoms.VorosMellin | cf. l. 4830–4838 |  |
| `K3Atoms.VorosMellin.tendsto_mul_mellin_indicator_Ioi_one` | K3Atoms.VorosMellin | cf. l. 5534–5537 |  |
| `K3Atoms.VorosSum.exp_logCanonProd` | K3Atoms.VorosSum | cf. `eq:det-zetanorm`, l. 4850 |  |
| `K3Atoms.VorosSum.integral_logCanonProd_mul_cpow` | K3Atoms.VorosSum | cf. l. 4829–4835; `eq:det-zetanorm`, l. 4850 |  |
| `K3Atoms.VorosSum.logCanonProd` | K3Atoms.VorosSum | cf. `eq:det-zetanorm`, l. 4850 |  |
| `K3Atoms.VorosSum.voroLog` | K3Atoms.VorosSum | cf. `eq:det-zetanorm`, l. 4850 |  |
| `K3Atoms.ZetaSign.wrong_sign_forces_zeta_one_zero` | K3Atoms.ZetaSign | cf. `eq:det-zetanorm`, l. 4850 |  |

