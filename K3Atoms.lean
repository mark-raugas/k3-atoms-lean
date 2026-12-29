import K3Atoms.BesselK0Estimates
import K3Atoms.BesselK0Gap
import K3Atoms.BesselK0Input
import K3Atoms.CYIndec
import K3Atoms.CentralCharge
import K3Atoms.Centroid
import K3Atoms.ConjJumps
import K3Atoms.CubicFourfoldBeilinson
import K3Atoms.CubicKTheory
import K3Atoms.CubicThreefoldTerminality
import K3Atoms.DetAmbiguity
import K3Atoms.DetBetaBound
import K3Atoms.DetBetaContiguous
import K3Atoms.DetBohrSommerfeld
import K3Atoms.DetBorelStep
import K3Atoms.DetCensusBeta
import K3Atoms.DetCensusChart
import K3Atoms.DetCensusCore
import K3Atoms.DetCensusEta
import K3Atoms.DetCensusLocate
import K3Atoms.DetCensusWall
import K3Atoms.DetDiscM
import K3Atoms.DetEffConst
import K3Atoms.DetEvalResidual
import K3Atoms.DetHadamard
import K3Atoms.DetLG
import K3Atoms.DetLGBeta
import K3Atoms.DetLGExt
import K3Atoms.DetLGLiouville
import K3Atoms.DetLGMain
import K3Atoms.DetLGOrder
import K3Atoms.DetLGSector
import K3Atoms.DetLGStrip
import K3Atoms.DetLGTail
import K3Atoms.DetLGUnique
import K3Atoms.DetLGVolterra
import K3Atoms.DetLeastTerm
import K3Atoms.DetLeastTermPos
import K3Atoms.DetOffSlice
import K3Atoms.DetPhase
import K3Atoms.DetPositivityExact
import K3Atoms.DetStokesJump
import K3Atoms.DetStokesOffSlice
import K3Atoms.DetTSystem
import K3Atoms.DetTau0
import K3Atoms.DetThreeState
import K3Atoms.DetThreeStateAtlas
import K3Atoms.DetTwoRay
import K3Atoms.DetTwoTerm
import K3Atoms.DetTwoTermOffSlice
import K3Atoms.DetWinding
import K3Atoms.DetZetaRes
import K3Atoms.DualSlicing
import K3Atoms.EntryTime
import K3Atoms.ExtExceptional
import K3Atoms.G3Inequalities
import K3Atoms.GammaValues
import K3Atoms.GapMonotone
import K3Atoms.GluedGeometric
import K3Atoms.Gluing
import K3Atoms.HWKB
import K3Atoms.HWKBConsequences
import K3Atoms.HWKBVoros
import K3Atoms.HWKBVorosNoCont
import K3Atoms.KrzSelection
import K3Atoms.KunnethTables
import K3Atoms.KuzA2Lattice
import K3Atoms.LegendreComplex
import K3Atoms.LegendreMonodromy
import K3Atoms.LegendrePeriods
import K3Atoms.LemniscaticPeriods
import K3Atoms.LevinAbel
import K3Atoms.LevinCartan
import K3Atoms.LevinDensity
import K3Atoms.LevinGrowth
import K3Atoms.LevinIndicator
import K3Atoms.LevinIntegrals
import K3Atoms.LevinNear
import K3Atoms.LevinProduct
import K3Atoms.LevinSector
import K3Atoms.LevinSingleRay
import K3Atoms.LiftUniqueness
import K3Atoms.LoopPeriods
import K3Atoms.LoopPeriodsBasis
import K3Atoms.LoopPeriodsBranch
import K3Atoms.LoopPeriodsCircle
import K3Atoms.LoopPeriodsPrimitive
import K3Atoms.LoopPeriodsRotation
import K3Atoms.Mathlib.BesselI
import K3Atoms.Mathlib.BesselK0
import K3Atoms.Mathlib.BesselK0Integral
import K3Atoms.Mathlib.BesselK0Uniform
import K3Atoms.Mathlib.BetaMellin
import K3Atoms.Mathlib.CircleReflect
import K3Atoms.Mathlib.EllipticLegendre
import K3Atoms.Mathlib.PathTransport
import K3Atoms.MirrorModels
import K3Atoms.NaturalSOD
import K3Atoms.NaturalSODModel
import K3Atoms.NaturalTail
import K3Atoms.P1Classes
import K3Atoms.P1Duality
import K3Atoms.PainleveDictionary
import K3Atoms.PainleveLaurent
import K3Atoms.Pentagon
import K3Atoms.PeriodLink
import K3Atoms.Periods
import K3Atoms.PhaseAlignment
import K3Atoms.ProdResonance
import K3Atoms.QcPerturb
import K3Atoms.QuantumPeriods
import K3Atoms.QuantumPeriodsHigher
import K3Atoms.QuasiConvergence
import K3Atoms.RealPeriods
import K3Atoms.Reduction
import K3Atoms.RotationSymmetry
import K3Atoms.Sectoriality
import K3Atoms.SectorialityLemma
import K3Atoms.SimpleEigenvalue
import K3Atoms.SingleMassScale
import K3Atoms.SliceBetaPeriods
import K3Atoms.SpecialValues
import K3Atoms.SplittingTaylor
import K3Atoms.StabilityElementary
import K3Atoms.StripContour
import K3Atoms.StripLemma
import K3Atoms.TauCeti.GL2PlusAction
import K3Atoms.UniformSplitting
import K3Atoms.VorosContinuation
import K3Atoms.VorosDictionary
import K3Atoms.VorosExample
import K3Atoms.VorosExampleShift
import K3Atoms.VorosExampleWKB
import K3Atoms.VorosKernel
import K3Atoms.VorosMellin
import K3Atoms.VorosSum
import K3Atoms.VorosZetaReg
import K3Atoms.WKBAlgebra
import K3Atoms.WallSplitting
import K3Atoms.WronskianConjugation
import K3Atoms.ZetaReflection
import K3Atoms.ZetaSign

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
