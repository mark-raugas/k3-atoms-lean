module

public import K3Atoms.BesselK0Estimates
public import K3Atoms.BesselK0Gap
public import K3Atoms.BesselK0Input
public import K3Atoms.CYIndec
public import K3Atoms.CentralCharge
public import K3Atoms.Centroid
public import K3Atoms.ConjJumps
public import K3Atoms.CubicFourfoldBeilinson
public import K3Atoms.CubicKTheory
public import K3Atoms.CubicThreefoldTerminality
public import K3Atoms.DetAmbiguity
public import K3Atoms.DetBetaBound
public import K3Atoms.DetBetaContiguous
public import K3Atoms.DetBohrSommerfeld
public import K3Atoms.DetBorelStep
public import K3Atoms.DetCensusBeta
public import K3Atoms.DetCensusChart
public import K3Atoms.DetCensusCore
public import K3Atoms.DetCensusEta
public import K3Atoms.DetCensusLocate
public import K3Atoms.DetCensusWall
public import K3Atoms.DetDiscM
public import K3Atoms.DetEffConst
public import K3Atoms.DetEvalResidual
public import K3Atoms.DetHadamard
public import K3Atoms.DetLG
public import K3Atoms.DetLGBeta
public import K3Atoms.DetLGExt
public import K3Atoms.DetLGLiouville
public import K3Atoms.DetLGMain
public import K3Atoms.DetLGOrder
public import K3Atoms.DetLGSector
public import K3Atoms.DetLGStrip
public import K3Atoms.DetLGTail
public import K3Atoms.DetLGUnique
public import K3Atoms.DetLGVolterra
public import K3Atoms.DetLeastTerm
public import K3Atoms.DetLeastTermPos
public import K3Atoms.DetOffSlice
public import K3Atoms.DetPhase
public import K3Atoms.DetPositivityExact
public import K3Atoms.DetStokesJump
public import K3Atoms.DetStokesOffSlice
public import K3Atoms.DetTSystem
public import K3Atoms.DetTau0
public import K3Atoms.DetThreeState
public import K3Atoms.DetThreeStateAtlas
public import K3Atoms.DetTwoRay
public import K3Atoms.DetTwoTerm
public import K3Atoms.DetTwoTermOffSlice
public import K3Atoms.DetWinding
public import K3Atoms.DetZetaRes
public import K3Atoms.DualSlicing
public import K3Atoms.EntryTime
public import K3Atoms.ExtExceptional
public import K3Atoms.G3Inequalities
public import K3Atoms.GammaValues
public import K3Atoms.GapMonotone
public import K3Atoms.GluedGeometric
public import K3Atoms.Gluing
public import K3Atoms.HWKB
public import K3Atoms.HWKBConsequences
public import K3Atoms.HWKBVoros
public import K3Atoms.HWKBVorosNoCont
public import K3Atoms.KrzSelection
public import K3Atoms.KunnethTables
public import K3Atoms.KuzA2Lattice
public import K3Atoms.LegendreComplex
public import K3Atoms.LegendreMonodromy
public import K3Atoms.LegendrePeriods
public import K3Atoms.LemniscaticPeriods
public import K3Atoms.LevinAbel
public import K3Atoms.LevinCartan
public import K3Atoms.LevinDensity
public import K3Atoms.LevinGrowth
public import K3Atoms.LevinIndicator
public import K3Atoms.LevinIntegrals
public import K3Atoms.LevinNear
public import K3Atoms.LevinProduct
public import K3Atoms.LevinSector
public import K3Atoms.LevinSingleRay
public import K3Atoms.LiftUniqueness
public import K3Atoms.LoopPeriods
public import K3Atoms.LoopPeriodsBasis
public import K3Atoms.LoopPeriodsBranch
public import K3Atoms.LoopPeriodsCircle
public import K3Atoms.LoopPeriodsPrimitive
public import K3Atoms.LoopPeriodsRotation
public import K3Atoms.Mathlib.BesselI
public import K3Atoms.Mathlib.BesselK0
public import K3Atoms.Mathlib.BesselK0Integral
public import K3Atoms.Mathlib.BesselK0Uniform
public import K3Atoms.Mathlib.BetaMellin
public import K3Atoms.Mathlib.CircleReflect
public import K3Atoms.Mathlib.EllipticLegendre
public import K3Atoms.Mathlib.PathTransport
public import K3Atoms.MirrorModels
public import K3Atoms.NaturalSOD
public import K3Atoms.NaturalSODModel
public import K3Atoms.NaturalTail
public import K3Atoms.P1Classes
public import K3Atoms.P1Duality
public import K3Atoms.PainleveDictionary
public import K3Atoms.PainleveLaurent
public import K3Atoms.Pentagon
public import K3Atoms.PeriodLink
public import K3Atoms.Periods
public import K3Atoms.PhaseAlignment
public import K3Atoms.ProdResonance
public import K3Atoms.QcPerturb
public import K3Atoms.QuantumPeriods
public import K3Atoms.QuantumPeriodsHigher
public import K3Atoms.QuasiConvergence
public import K3Atoms.RealPeriods
public import K3Atoms.Reduction
public import K3Atoms.RotationSymmetry
public import K3Atoms.Sectoriality
public import K3Atoms.SectorialityLemma
public import K3Atoms.SimpleEigenvalue
public import K3Atoms.SingleMassScale
public import K3Atoms.SliceBetaPeriods
public import K3Atoms.SpecialValues
public import K3Atoms.SplittingTaylor
public import K3Atoms.StabilityElementary
public import K3Atoms.StripContour
public import K3Atoms.StripLemma
public import K3Atoms.TauCeti.GL2PlusAction
public import K3Atoms.UniformSplitting
public import K3Atoms.VorosContinuation
public import K3Atoms.VorosDictionary
public import K3Atoms.VorosExample
public import K3Atoms.VorosExampleShift
public import K3Atoms.VorosExampleWKB
public import K3Atoms.VorosKernel
public import K3Atoms.VorosMellin
public import K3Atoms.VorosSum
public import K3Atoms.VorosZetaReg
public import K3Atoms.WKBAlgebra
public import K3Atoms.WallSplitting
public import K3Atoms.WronskianConjugation
public import K3Atoms.ZetaReflection
public import K3Atoms.ZetaSign

/-!
# K3Atoms: Lean 4 formalization for arXiv:2608.12191v4

M. Raugas, *K3 atoms of the cubic fourfold and the BPS structure of the Painlevé I determinant
line*, arXiv:2608.12191 (v4). This file imports every module of the library.

Mathlib and Tau Ceti have no derived categories of coherent sheaves, semiorthogonal
decompositions, concrete stability conditions, zeta regularisation or Borel summation, so each
result is proved outright, proved in an abstract model whose fields are the cited categorical
inputs, or proved conditionally on cited results taken as hypotheses; each module docstring says
which. Paper-facing declarations carry `v3:` tags (label and line of the v3 source);
`docs/V4-RESULTS-MAP.md` lists them by the labels and sections of v4, and
`docs/V3-RESULTS-MAP.md` by the lines of v3.
-/

@[expose] public section
