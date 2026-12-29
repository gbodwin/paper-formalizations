import SymEndpoint
import PartRise
import PartCompareNorm
import LinkLoopless
import TrialRuntime
import CompactChoice
import CompactGraph
import CompactPair
import CompactSelect
import CompactState
import CompactStrong
import CompactTable
import LearnBranch
import LearnCalc
import LearnChoose
import LearnCount
import LearnFeed
import LearnInspect
import LearnLoop
import LearnMachine
import LearnMath
import LearnPrelude
import LearnPrograms
import LearnRead
import LearnReward
import LearnSeed
import OrbitAxis
import OrbitField
import OrbitGenerate
import OrbitPivot
import OrbitPlay
import OrbitQueue
import OrbitRead
import OrbitScale
import OrbitTest
import RoundState
import RoundTable
import TreeBuild
import TreeCap
import TreeInput
import TreeLaunch
import TreeMemory
import TreeReady
import TreeSixteen
import TreeSplit
import TreeState
import BatchBase
import BatchCall
import BatchLoop
import BatchOrder
import BatchWork
import GraphCases
import GraphControl
import GraphEdge
import GraphEmit
import GraphGrid
import GraphMachine
import LaunchControl
import LaunchHeader
import LaunchMachine
import LaunchRead
import PackBlock
import PackBuffer
import PackCell
import PackColumns
import PackCount
import PackEmit
import PackPair
import PackPort
import PackRhs
import PackSimple
import PackUnique
import RankAccess
import RankCompare
import RankKey
import RankRead
import RankScan
import RankScore
import RankState
import SelectControl
import SelectCount
import SelectEnd
import SelectGrid
import SelectInput
import SelectMachine
import SelectTotal
import SelectUnary
import AdaptiveBounds
import AdaptiveClean
import AdaptiveHandoff
import AdaptiveLoop
import AdaptiveMachine
import AdaptiveStep
import AxisAssemble
import AxisBranches
import AxisEliminate
import AxisFind
import AxisLoop
import AxisMap
import AxisPieces
import AxisProbe
import AxisRows
import AxisScan
import AxisSign
import AxisTest
import AxisWork
import CalibCode
import CalibCompare
import CalibInstall
import CalibLiteral
import CalibMachine
import CalibMath
import CalibRoute
import CalibRun
import CalibSeed
import DepthBound
import DepthCount
import DepthMachine
import DepthUnary
import LevelCompare
import LevelMask
import LevelOutput
import LevelPair
import LevelRecover
import LevelReply
import LevelStep
import KeyAdd
import KeyAggregate
import KeyBatch
import KeyBatchRun
import KeyBuild
import KeyCell
import KeyCompress
import KeyCycle
import KeyDevice
import KeyDigits
import KeyEval
import KeyExact
import KeyExchange
import KeyFinish
import KeyFloor
import KeyFork
import KeyInner
import KeyLayout
import KeyLeaf
import KeyMath
import KeyNode
import KeyOrder
import KeyOrdered
import KeyOuter
import KeyPacket
import KeyParse
import KeyPile
import KeyPort
import KeyPost
import KeyProbe
import KeyQuery
import KeySchedule
import KeySearch
import KeySeen
import KeySixteen
import KeyStream
import KeyStrong
import KeySum
import KeyTariff
import KeyTurn
import KeyWinner
import KeyWrite
import AddrAccess
import AddrAdaptive
import AddrApply
import AddrBatch
import AddrBlock
import AddrControl
import AddrEndpoint
import AddrExchange
import AddrFork
import AddrGenerator
import AddrGrid
import AddrIO
import AddrInstall
import AddrJoin
import AddrLayout
import AddrLeaf
import AddrLoops
import AddrMagnitude
import AddrMemory
import AddrMerge
import AddrOffsets
import AddrOuter
import AddrPair
import AddrPivot
import AddrRecords
import AddrReplace
import AddrRequest
import AddrResidual
import AddrScore
import AddrWeak
import AddrWeakEndpoint
import AddrWeights
import RoundChange
import RoundClosed
import RoundCopy
import RoundDriver
import RoundEdges
import RoundFeed
import RoundFlags
import RoundIter
import RoundMatrix
import RoundMinimum
import RoundModel
import RoundPack
import RoundPool
import RoundPrepare
import RoundReturn
import RoundSixteen
import RoundTrace
import ScalarBits
import ScalarDivide
import ScalarEndpoints
import ScalarEngine
import ScalarEuclid
import ScalarFormula
import ScalarMachine
import ScalarNormal
import ScalarPad
import ScalarProgram
import ScalarQuotient
import ScalarRaw
import ScalarReduce
import ScalarScope
import ScalarSum
import ScalarThree
import ScalarTrim
import ScalarZero
import Approved16
import GateBound
import GateCompare
import GateContest
import GateController
import GateFetch
import GateIndex
import GateMultiply
import GateOptimization
import GateProduct
import GateSigned
import GateSupplied
import GateTrace
import GateWalk
import GateWinner
import BitRound
import BasisPlay
import BasisSearch
import OWCalibration
import OWTolerance
import OccBits
import OccBound
import OccCalls
import OccCost
import OccDriver
import OccGraph
import OccGuarantee
import OccIndex
import OccLiteral
import OccRel
import OccRun
import OccStep
import OccTheorem
import RBatch
import RGenerate
import RLiteral
import RMatrix
import RNext
import RResult
import RRun
import RScore
import RuleBits
import RuleCap
import RuleCore
import RuleLoops
import RulePool
import RuleRegret
import RuleScan
import RuleSchemes
import RuleShort
import RuleTable
import UniformRun
import WCache
import WCut
import WExact
import WFail
import WFull
import WJoin
import WLChoose
import WLCore
import WLPay
import WLPlay
import WLTest
import WLTrain
import WLoopJoin
import WMatrix
import WPass
import WPrefix
import WSCuts
import WSDense
import WSMain
import WSNotes
import WSScan
import WSScore
import WSeek
import WTAll
import WTBuffer
import WTBuild
import WTExecute
import WTGeneric
import WTGuard
import WTKeys
import WTLoops
import WTPad
import WTScore
import WTSolve
import WTTree
import WTWords
import ExtendedReview
import PivotMeter
import SelectorRunNotes
import RefineRunOracle
import Lean
open Lean
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let modules := env.allImportedModuleNames
  let names := ((← IO.FS.readFile "combined.txt").splitOn "\n").filter (· != "")
  let roots := names.map String.toName
  unless roots.length == 808 && roots.eraseDups.length == 808 do
    throwError "unexpected project inventory"
  for m in roots do
    unless modules.contains m do throwError "missing {m}"
  let owned := modules.map (fun m => roots.contains m)
  let mut todo : Array Name := #[]
  let mut counts : Std.HashMap Name Nat := {}
  let mut t : Nat := 0
  let mut total : Nat := 0
  for (n,ci) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? n then
      if owned[idx.toNat]! then
        let m := modules[idx.toNat]!
        counts := counts.insert m (counts.getD m 0 + 1)
        total := total + 1
        if ci.isUnsafe then throwError "unsafe project constant {n}"
        if let .axiomInfo _ := ci then throwError "axiom in project {n}"
        if let .thmInfo _ := ci then t := t + 1
        todo := todo.push n
  let mut seen : Std.HashSet Name := {}
  let mut axs : Std.HashSet Name := {}
  let kernel := env.toKernelEnv
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some ci := kernel.find? n | throwError "absent kernel declaration {n}"
    todo := todo ++ ci.type.getUsedConstants
    match ci with
    | .axiomInfo _ =>
      axs := axs.insert n
      unless #[`propext,`Classical.choice,`Quot.sound].contains n do
        throwError "unapproved axiom {n}"
    | .defnInfo d => todo := todo ++ d.value.getUsedConstants
    | .thmInfo d => todo := todo ++ d.value.getUsedConstants
    | .opaqueInfo d => todo := todo ++ d.value.getUsedConstants
    | .inductInfo d => todo := todo ++ d.ctors.toArray
    | _ => pure ()
  for m in roots do
    let c := counts.getD m 0
    if c == 0 && !#[`BaseReview,`GraphRegularity,`UnifiedReview,`ExtendedReview].contains m then
      throwError "empty module {m}"
    logInfo m!"{m} {c}"
  logInfo m!"Project modules {roots.length}, project declarations {total}, theorem constants {t}"
  logInfo m!"Kernel dependencies inclusive {seen.size}, reachable axioms {axs.toList}"
