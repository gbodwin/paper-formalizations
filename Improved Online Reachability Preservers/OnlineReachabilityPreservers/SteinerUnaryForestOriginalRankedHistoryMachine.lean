import Mathlib.Data.Fin.VecNotation
import OnlineReachabilityPreservers.SteinerUnaryRankedHistoryRowsMachine

/-! Run the ranked history scan directly on one original graph and arrival trace. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

/-- The fixed scan operands and the sequence of ranked draws. -/
structure SteinerOriginalRankedHistoryInput where
  sampleTier : ℕ
  tier : ℕ
  state : ℕ × Bool
  requests : List SteinerRankedHistoryDraw
  deriving DecidableEq

abbrev SteinerOriginalRankedHistorySymbol := Bool ⊕ SteinerWeightedRoundingContextSymbol

private abbrev RankedWord := Unit ⊕ Option Bool
private abbrev OriginalRankedHistorySymbol := SteinerOriginalRankedHistorySymbol

/-- The binary letters share their tags with the output of the original capacity machine. -/
def steinerOriginalRankedHistoryWire : RankedWord → SteinerOriginalRankedHistorySymbol
  | Sum.inl _ => Sum.inl false
  | Sum.inr symbol => Sum.inr (steinerForestOriginalCapacityReadSymbol symbol)

private def originalRankedHistoryBoundary : OriginalRankedHistorySymbol := Sum.inl true
private def originalRankedHistoryRowsBoundary : OriginalRankedHistorySymbol := steinerOriginalRankedHistoryWire (Sum.inl ())

private def originalRankedHistoryHeader (input : SteinerOriginalRankedHistoryInput) : List OriginalRankedHistorySymbol :=
  (encodeSteinerUnaryForestHistoryBitScan input.sampleTier input.tier input.state []).map steinerOriginalRankedHistoryWire

private def originalRankedHistoryRequests (input : SteinerOriginalRankedHistoryInput) : List OriginalRankedHistorySymbol :=
  (encodeSteinerUnaryRankedHistoryDraws input.requests).map steinerOriginalRankedHistoryWire

/-- Keep the scan header and ranked draws outside the original trace computation. -/
def encodeSteinerUnaryForestOriginalRankedHistory {n : ℕ} (h : ℕ)
    (graph arrivals : List (Fin n × Fin n)) (input : SteinerOriginalRankedHistoryInput) :
    List SteinerOriginalRankedHistorySymbol :=
  originalRankedHistoryHeader input++originalRankedHistoryBoundary::
    (originalRankedHistoryRequests input++originalRankedHistoryBoundary::
      (encodeSteinerUnaryForestOriginalCapacities h graph arrivals).map Sum.inr)

private def originalRankedHistorySelectedRows {n : ℕ} (h : ℕ) (graph arrivals : List (Fin n × Fin n))
    (input : SteinerOriginalRankedHistoryInput) : List (List Bool × List Bool) :=
  steinerRankedHistoryRows (steinerForestIntrinsicCapacityCells graph.toFinset h arrivals)
    (steinerForestNetworkSize n h) input.requests

/-- The exact decisions obtained by reading the ranks from the original trace's capacity table. -/
def steinerUnaryForestOriginalRankedHistoryAnswer {n : ℕ} (h : ℕ) (graph arrivals : List (Fin n × Fin n))
    (input : SteinerOriginalRankedHistoryInput) : List SteinerOriginalRankedHistorySymbol :=
  (steinerUnaryForestHistoryBitScanAnswer input.sampleTier input.tier input.state
    (originalRankedHistorySelectedRows h graph arrivals input)).map steinerOriginalRankedHistoryWire

/-- Supply the canonical ranks and draws in increasing depth and start at full tier capacity. -/
def steinerForestOriginalRankedHistoryInput {n : ℕ} (h : ℕ) (graph : List (Fin n × Fin n))
    (root : Fin n) (side : Bool) (node : HeightNode (Fin n) h)
    (tier : Fin ((forestScale graph.toFinset h).log2+1))
    (sample : ForestRootSample (Fin n) h (forestScale graph.toFinset h)) : SteinerOriginalRankedHistoryInput :=
  ⟨(forestScale graph.toFinset h).log2+1,tier.val,(tier.val+1,true),
    steinerForestOriginalRankedDraws h root side node (fun v => (sample.2 side v).val.bits)⟩

/-- Canonical ranks and draws give the original forest-leg verdict and minimum for the supplied tier. -/
theorem steinerUnaryForestOriginalRankedHistoryAnswer_original {n : ℕ} (h : ℕ) (graph arrivals : List (Fin n × Fin n))
    (root : Fin n) (side : Bool) (node : HeightNode (Fin n) h)
    (tier : Fin ((forestScale graph.toFinset h).log2+1))
    (sample : ForestRootSample (Fin n) h (forestScale graph.toFinset h)) :
    let G := graph.toFinset
    let scale := forestScale G h
    let charges := (forestFractionalRun G h arrivals).1
    let clipped := fun v => min (forestLegUnits G charges scale root side v) scale
    steinerUnaryForestOriginalRankedHistoryAnswer h graph arrivals
      (steinerForestOriginalRankedHistoryInput h graph root side node tier sample) =
      steinerOriginalRankedHistoryWire (Sum.inr (some (decide (forestLegSelected G charges scale root tier sample side node)))) ::
        List.replicate (steinerHistoryCapacityWidth tier.val clipped node) (steinerOriginalRankedHistoryWire (Sum.inr (some true))) := by
  let input := steinerForestOriginalRankedHistoryInput h graph root side node tier sample
  have rows : originalRankedHistorySelectedRows h graph arrivals input =
      steinerForestHistoryBitRows node (steinerForestOriginalLegCapacityWord h graph arrivals root side)
        (fun v => (sample.2 side v).val.bits) :=
    steinerRankedHistoryRows_original h graph arrivals root side node (fun v => (sample.2 side v).val.bits)
  change (steinerUnaryForestHistoryBitScanAnswer ((forestScale graph.toFinset h).log2+1) tier.val (tier.val+1,true)
    (originalRankedHistorySelectedRows h graph arrivals input)).map
    steinerOriginalRankedHistoryWire = _
  rw [rows]
  rw [steinerUnaryForestHistoryBitScanAnswer_original h graph arrivals root side node tier sample]
  simp only [List.map_cons,List.map_replicate]

private abbrev OriginalRankedHistoryCapacity := steinerUnaryForestOriginalCapacityCellsMachine
private abbrev OriginalRankedHistoryRows := steinerUnaryRankedHistoryRowsMachine
private abbrev OriginalRankedHistoryScan := steinerUnaryForestHistoryBitScanMachine

private instance : Fintype OriginalRankedHistoryCapacity.Λ := OriginalRankedHistoryCapacity.ΛFin
private instance : Fintype OriginalRankedHistoryCapacity.σ := OriginalRankedHistoryCapacity.σFin
private instance : Fintype OriginalRankedHistoryRows.Λ := OriginalRankedHistoryRows.ΛFin
private instance : Fintype OriginalRankedHistoryRows.σ := OriginalRankedHistoryRows.σFin
private instance : Fintype OriginalRankedHistoryScan.Λ := OriginalRankedHistoryScan.ΛFin
private instance : Fintype OriginalRankedHistoryScan.σ := OriginalRankedHistoryScan.σFin

private inductive OriginalRankedHistoryMove where
  | saveHeader | saveRequests | reverseTable | feedRequests | feedTable | feedHeader
  deriving DecidableEq

private instance : Fintype OriginalRankedHistoryMove where
  elems := {.saveHeader,.saveRequests,.reverseTable,.feedRequests,.feedTable,.feedHeader}
  complete := by intro part; cases part <;> simp

private inductive OriginalRankedHistoryLabel where
  | move (part : OriginalRankedHistoryMove)
  | table (label : OriginalRankedHistoryCapacity.Λ)
  | rows (label : OriginalRankedHistoryRows.Λ)
  | scan (label : OriginalRankedHistoryScan.Λ)
  | finish
  deriving Fintype

private abbrev OriginalRankedHistoryRegister :=
  Option OriginalRankedHistorySymbol × OriginalRankedHistoryCapacity.σ × OriginalRankedHistoryRows.σ × OriginalRankedHistoryScan.σ

private abbrev OriginalRankedHistoryCode :=
  StackMachineTag.Program (Fin 81) OriginalRankedHistorySymbol OriginalRankedHistoryLabel OriginalRankedHistoryRegister

private def originalRankedHistoryRegister (seen : Option OriginalRankedHistorySymbol) : OriginalRankedHistoryRegister :=
  (seen,OriginalRankedHistoryCapacity.initialState,OriginalRankedHistoryRows.initialState,OriginalRankedHistoryScan.initialState)

private def originalRankedHistoryInitial : OriginalRankedHistoryRegister := originalRankedHistoryRegister none

private def originalRankedHistoryRead : OriginalRankedHistorySymbol → Option RankedWord
  | Sum.inl false => some (Sum.inl ())
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr word))))) => some (Sum.inr word)
  | _ => none

private theorem originalRankedHistoryRead_wire (word : RankedWord) :
    originalRankedHistoryRead (steinerOriginalRankedHistoryWire word) = some word := by
  cases word with
  | inl tag => cases tag; rfl
  | inr symbol => rfl

private def originalRankedHistoryCapacitySlots : Fin 78 ↪ Fin 81 := Fin.castLEEmb (by decide)

private def originalRankedHistoryRowsSlots : Fin 17 ↪ Fin 81 :=
  ((Fin.castLEEmb (by decide)).trans (Equiv.swap (0 : Fin 81) 22).toEmbedding).trans
    (Equiv.swap (16 : Fin 81) 45).toEmbedding

private def originalRankedHistoryScanSlots : Fin 13 ↪ Fin 81 :=
  ((Fin.castLEEmb (by decide)).trans (Equiv.swap (0 : Fin 81) 45).toEmbedding).trans
    (Equiv.swap (6 : Fin 81) 22).toEmbedding

private def originalRankedHistoryCapacityTag : StackMachineTag SteinerWeightedRoundingContextSymbol
    OriginalRankedHistorySymbol OriginalRankedHistoryCapacity.Λ OriginalRankedHistoryLabel
    OriginalRankedHistoryCapacity.σ OriginalRankedHistoryRegister where
  writeSymbol := Sum.inr
  readSymbol := Sum.getRight?
  writeLabel := .table
  writeRegister state := (none,state,OriginalRankedHistoryRows.initialState,OriginalRankedHistoryScan.initialState)
  readRegister r := r.2.1
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def originalRankedHistoryRowsTag : StackMachineTag RankedWord
    OriginalRankedHistorySymbol OriginalRankedHistoryRows.Λ OriginalRankedHistoryLabel
    OriginalRankedHistoryRows.σ OriginalRankedHistoryRegister where
  writeSymbol := steinerOriginalRankedHistoryWire
  readSymbol := originalRankedHistoryRead
  writeLabel := .rows
  writeRegister state := (none,OriginalRankedHistoryCapacity.initialState,state,OriginalRankedHistoryScan.initialState)
  readRegister r := r.2.2.1
  read_written_symbol := originalRankedHistoryRead_wire
  read_written_register _ := rfl

private def originalRankedHistoryScanTag : StackMachineTag RankedWord
    OriginalRankedHistorySymbol OriginalRankedHistoryScan.Λ OriginalRankedHistoryLabel
    OriginalRankedHistoryScan.σ OriginalRankedHistoryRegister where
  writeSymbol := steinerOriginalRankedHistoryWire
  readSymbol := originalRankedHistoryRead
  writeLabel := .scan
  writeRegister state := (none,OriginalRankedHistoryCapacity.initialState,OriginalRankedHistoryRows.initialState,state)
  readRegister r := r.2.2.2
  read_written_symbol := originalRankedHistoryRead_wire
  read_written_register _ := rfl

private instance : DecidableEq OriginalRankedHistorySymbol := @instDecidableEqSum _ _ inferInstance
  (@instDecidableEqSum _ _ instDecidableEqSteinerForestWeightedStartupSymbol
    (inferInstanceAs (DecidableEq (Unit ⊕ (Unit ⊕ (Bool ⊕ (Bool ⊕ Option Bool)))))))

private def originalRankedHistoryMove (source destination : Fin 81) (apart : source ≠ destination)
    (delimiter : Option OriginalRankedHistorySymbol) (inserted : List OriginalRankedHistorySymbol)
    (part : OriginalRankedHistoryMove) (after : OriginalRankedHistoryLabel) :
    StackPrefixMove (Fin 81) OriginalRankedHistorySymbol OriginalRankedHistoryLabel OriginalRankedHistoryRegister where
  source := source
  destination := destination
  apart := apart
  delimiter := delimiter
  insert := inserted
  again := .move part
  after := some after
  initial := originalRankedHistoryInitial
  record := originalRankedHistoryRegister
  read := Prod.fst
  read_record _ := rfl

private def originalRankedHistoryTransfer : OriginalRankedHistoryMove →
    StackPrefixMove (Fin 81) OriginalRankedHistorySymbol OriginalRankedHistoryLabel OriginalRankedHistoryRegister
  | .saveHeader => originalRankedHistoryMove 45 78 (by decide) (some originalRankedHistoryBoundary) [] .saveHeader
      (.move .saveRequests)
  | .saveRequests => originalRankedHistoryMove 45 79 (by decide) (some originalRankedHistoryBoundary) [] .saveRequests
      (.table OriginalRankedHistoryCapacity.main)
  | .reverseTable => originalRankedHistoryMove 22 80 (by decide) none [] .reverseTable (.move .feedRequests)
  | .feedRequests => originalRankedHistoryMove 79 22 (by decide) none [originalRankedHistoryRowsBoundary] .feedRequests
      (.move .feedTable)
  | .feedTable => originalRankedHistoryMove 80 22 (by decide) none [] .feedTable (.rows OriginalRankedHistoryRows.main)
  | .feedHeader => originalRankedHistoryMove 78 45 (by decide) none [] .feedHeader (.scan OriginalRankedHistoryScan.main)

private def originalRankedHistoryProgram : OriginalRankedHistoryLabel → OriginalRankedHistoryCode
  | .move part => (originalRankedHistoryTransfer part).code
  | .table label => StackIndexEmbedding.statement originalRankedHistoryCapacitySlots
      (originalRankedHistoryCapacityTag.returningStatement (.move .reverseTable) (OriginalRankedHistoryCapacity.m label))
  | .rows label => StackIndexEmbedding.statement originalRankedHistoryRowsSlots
      (originalRankedHistoryRowsTag.returningStatement (.move .feedHeader) (OriginalRankedHistoryRows.m label))
  | .scan label => StackIndexEmbedding.statement originalRankedHistoryScanSlots
      (originalRankedHistoryScanTag.returningStatement .finish (OriginalRankedHistoryScan.m label))
  | .finish => halt

/-- Compute one original-trace capacity table, assemble the requested rows, and scan the leg natively. -/
abbrev steinerUnaryForestOriginalRankedHistoryMachine : FinTM2 where
  K := Fin 81
  k₀ := 45
  k₁ := 22
  Γ _ := OriginalRankedHistorySymbol
  Λ := OriginalRankedHistoryLabel
  σ := OriginalRankedHistoryRegister
  m := originalRankedHistoryProgram
  main := .move .saveHeader
  initialState := originalRankedHistoryInitial

private def originalRankedHistoryTapes (fields : List (Fin 81 × List OriginalRankedHistorySymbol)) :
    Fin 81 → List OriginalRankedHistorySymbol :=
  fields.foldr (fun field prior => Function.update prior field.1 field.2) (fun _ => [])

private def originalRankedHistoryCfg (label : Option OriginalRankedHistoryLabel)
    (tapes : Fin 81 → List OriginalRankedHistorySymbol) : steinerUnaryForestOriginalRankedHistoryMachine.Cfg :=
  ⟨label,originalRankedHistoryInitial,tapes⟩

private abbrev OriginalRankedHistoryRun (a b : steinerUnaryForestOriginalRankedHistoryMachine.Cfg) (clock : ℕ) :=
  EvalsToInTime steinerUnaryForestOriginalRankedHistoryMachine.step a (some b) clock

private def originalRankedHistoryOne {a b : steinerUnaryForestOriginalRankedHistoryMachine.Cfg}
    (move : steinerUnaryForestOriginalRankedHistoryMachine.step a = some b) : OriginalRankedHistoryRun a b 1 :=
  ⟨⟨1,move⟩,le_rfl⟩

private def originalRankedHistoryThen {a b c : steinerUnaryForestOriginalRankedHistoryMachine.Cfg} {x y : ℕ}
    (first : OriginalRankedHistoryRun a b x) (second : OriginalRankedHistoryRun b c y) :
    OriginalRankedHistoryRun a c (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ first second

private theorem originalRankedHistoryWire_clean (word : List RankedWord) :
    originalRankedHistoryBoundary ∉ word.map steinerOriginalRankedHistoryWire := by
  simp only [List.mem_map,not_exists,not_and]
  intro symbol present
  cases symbol <;> simp [originalRankedHistoryBoundary,steinerOriginalRankedHistoryWire]

private def originalRankedHistorySplit
    (part : StackPrefixMove (Fin 81) OriginalRankedHistorySymbol OriginalRankedHistoryLabel OriginalRankedHistoryRegister)
    (on : originalRankedHistoryProgram part.again = part.code) (word suffix : List OriginalRankedHistorySymbol)
    (before after : Fin 81 → List OriginalRankedHistorySymbol)
    (input : before part.source = word++originalRankedHistoryBoundary::suffix)
    (clean : originalRankedHistoryBoundary ∉ word) (boundary : part.delimiter = some originalRankedHistoryBoundary)
    (shape : part.afterTapes word (originalRankedHistoryBoundary::suffix) before = after)
    (initial : part.initial = originalRankedHistoryInitial) :
    OriginalRankedHistoryRun (originalRankedHistoryCfg (some part.again) before) (originalRankedHistoryCfg part.after after)
      (word.length+1) := by
  have allowed (letter : OriginalRankedHistorySymbol) (present : letter ∈ word) : part.accept (some letter) = true := by
    have distinct : letter ≠ originalRankedHistoryBoundary := fun same => clean (same ▸ present)
    simp only [StackPrefixMove.accept,boundary,ne_eq,Option.some.injEq,decide_eq_true_eq]
    exact distinct
  have stop : part.accept (originalRankedHistoryBoundary::suffix).head? = false := by
    simp [StackPrefixMove.accept,boundary]
  have run := part.run (host := originalRankedHistoryProgram) on word (originalRankedHistoryBoundary::suffix) before input allowed stop
  rw [shape,initial] at run
  exact run

private def originalRankedHistoryMoveAll
    (part : StackPrefixMove (Fin 81) OriginalRankedHistorySymbol OriginalRankedHistoryLabel OriginalRankedHistoryRegister)
    (on : originalRankedHistoryProgram part.again = part.code) (word : List OriginalRankedHistorySymbol)
    (before after : Fin 81 → List OriginalRankedHistorySymbol) (input : before part.source = word)
    (boundary : part.delimiter = none) (shape : part.afterTapes word [] before = after)
    (initial : part.initial = originalRankedHistoryInitial) :
    OriginalRankedHistoryRun (originalRankedHistoryCfg (some part.again) before) (originalRankedHistoryCfg part.after after)
      (word.length+1) := by
  have run := part.runAll (host := originalRankedHistoryProgram) on word before input boundary
  rw [shape,initial] at run
  exact run

private def originalRankedHistorySave {n : ℕ} (h : ℕ) (graph arrivals : List (Fin n × Fin n))
    (input : SteinerOriginalRankedHistoryInput) :
    let word := encodeSteinerUnaryForestOriginalRankedHistory h graph arrivals input
    let raw := (encodeSteinerUnaryForestOriginalCapacities h graph arrivals).map (Sum.inr (α := Bool))
    let header := originalRankedHistoryHeader input
    let requests := originalRankedHistoryRequests input
    OriginalRankedHistoryRun
      (originalRankedHistoryCfg (some (.move .saveHeader)) (originalRankedHistoryTapes [(45,word)]))
      (originalRankedHistoryCfg (some (.table OriginalRankedHistoryCapacity.main))
        (originalRankedHistoryTapes [(45,raw),(78,header.reverse),(79,requests.reverse)]))
      (header.length+requests.length+2) := by
  let word := encodeSteinerUnaryForestOriginalRankedHistory h graph arrivals input
  let raw := (encodeSteinerUnaryForestOriginalCapacities h graph arrivals).map (Sum.inr (α := Bool))
  let header := originalRankedHistoryHeader input
  let requests := originalRankedHistoryRequests input
  let before := originalRankedHistoryTapes [(45,word)]
  let middle := originalRankedHistoryTapes [(45,requests++originalRankedHistoryBoundary::raw),(78,header.reverse)]
  let after := originalRankedHistoryTapes [(45,raw),(78,header.reverse),(79,requests.reverse)]
  let saveHeader := originalRankedHistoryTransfer .saveHeader
  let saveRequests := originalRankedHistoryTransfer .saveRequests
  have headerShape : saveHeader.afterTapes header (originalRankedHistoryBoundary::(requests++originalRankedHistoryBoundary::raw))
      before = middle := by
    change Function.update (Function.update before (78 : Fin 81) ([]++header.reverse++before 78))
      45 (requests++originalRankedHistoryBoundary::raw) = _
    have vacant : before 78 = [] := rfl
    rw [vacant,List.nil_append,List.append_nil]
    funext slot
    fin_cases slot <;> rfl
  have requestsShape : saveRequests.afterTapes requests (originalRankedHistoryBoundary::raw) middle = after := by
    change Function.update (Function.update middle (79 : Fin 81) ([]++requests.reverse++middle 79)) 45 raw = _
    have vacant : middle 79 = [] := rfl
    rw [vacant,List.nil_append,List.append_nil]
    funext slot
    fin_cases slot <;> rfl
  have first := originalRankedHistorySplit saveHeader rfl header (requests++originalRankedHistoryBoundary::raw)
    before middle rfl (originalRankedHistoryWire_clean _) rfl headerShape rfl
  have second := originalRankedHistorySplit saveRequests rfl requests raw middle after rfl (originalRankedHistoryWire_clean _)
    rfl requestsShape rfl
  have run := originalRankedHistoryThen first second
  refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
  change header.length+1+(requests.length+1) ≤ header.length+requests.length+2
  omega

private def originalRankedHistoryCapacityReply {n : ℕ} (h : ℕ) (graph arrivals : List (Fin n × Fin n)) :
    List SteinerWeightedRoundingContextSymbol :=
  (steinerUnaryForestOriginalCapacityCellsAnswer h graph arrivals).map (Sum.inr ∘ Sum.inr)

private def originalRankedHistoryTableWord {n : ℕ} (h : ℕ) (graph arrivals : List (Fin n × Fin n)) :
    List OriginalRankedHistorySymbol :=
  (originalRankedHistoryCapacityReply h graph arrivals).map Sum.inr

private noncomputable def originalRankedHistoryTableRun {n : ℕ} (h : ℕ) (graph arrivals : List (Fin n × Fin n))
    (header requests : List OriginalRankedHistorySymbol) :
    let raw := encodeSteinerUnaryForestOriginalCapacities h graph arrivals
    let table := originalRankedHistoryTableWord h graph arrivals
    OriginalRankedHistoryRun
      (originalRankedHistoryCfg (some (.table OriginalRankedHistoryCapacity.main))
        (originalRankedHistoryTapes [(45,raw.map Sum.inr),(78,header),(79,requests)]))
      (originalRankedHistoryCfg (some (.move .reverseTable)) (originalRankedHistoryTapes [(22,table),(78,header),(79,requests)]))
      ((steinerUnaryForestOriginalCapacityCellsClock h).eval raw.length) := by
  let raw := encodeSteinerUnaryForestOriginalCapacities h graph arrivals
  let reply := originalRankedHistoryCapacityReply h graph arrivals
  let passive := originalRankedHistoryTapes [(78,header),(79,requests)]
  let returned := OriginalRankedHistoryLabel.move OriginalRankedHistoryMove.reverseTable
  have spare (slot : Fin 78) : passive (originalRankedHistoryCapacitySlots slot) = [] := by
    have bound : (originalRankedHistoryCapacitySlots slot).val < 78 := slot.isLt
    have outHeader : originalRankedHistoryCapacitySlots slot ≠ 78 := by
      intro equal
      rw [equal] at bound
      exact (by decide : ¬(78 : Fin 81).val < 78) bound
    have outRequests : originalRankedHistoryCapacitySlots slot ≠ 79 := by
      intro equal
      rw [equal] at bound
      exact (by decide : ¬(79 : Fin 81).val < 78) bound
    simp [passive,originalRankedHistoryTapes,Function.update_of_ne,outHeader,outRequests]
  have first := StackIndexEmbedding.mountedReturn_mappedSingleton originalRankedHistoryCapacitySlots originalRankedHistoryCapacityTag
    returned passive spare (initList OriginalRankedHistoryCapacity raw) 45 raw (.table OriginalRankedHistoryCapacity.main)
    originalRankedHistoryInitial rfl rfl (fun _ => rfl)
  have last := StackIndexEmbedding.mountedReturn_mappedSingleton originalRankedHistoryCapacitySlots originalRankedHistoryCapacityTag
    returned passive spare (haltList OriginalRankedHistoryCapacity reply) 22 reply returned
    originalRankedHistoryInitial rfl rfl (fun _ => rfl)
  have child : TM2OutputsInTime OriginalRankedHistoryCapacity raw (some reply)
      ((steinerUnaryForestOriginalCapacityCellsClock h).eval raw.length) :=
    steinerUnaryForestOriginalCapacityCellsMachine_run h graph arrivals
  have run := StackIndexEmbedding.mountedReturn_run originalRankedHistoryCapacitySlots originalRankedHistoryCapacityTag
    returned passive (base := OriginalRankedHistoryCapacity.m) (host := originalRankedHistoryProgram) (fun _ => rfl) child
  rw [first,last] at run
  exact run

private def originalRankedHistoryRowsInput {n : ℕ} (h : ℕ) (graph arrivals : List (Fin n × Fin n))
    (input : SteinerOriginalRankedHistoryInput) : List RankedWord :=
  encodeSteinerUnaryRankedHistoryRows (steinerForestIntrinsicCapacityCells graph.toFinset h arrivals)
    (steinerForestNetworkSize n h) input.requests

private theorem originalRankedHistoryRowsInput_parts {n : ℕ} (h : ℕ) (graph arrivals : List (Fin n × Fin n))
    (input : SteinerOriginalRankedHistoryInput) :
    (originalRankedHistoryRowsInput h graph arrivals input).map steinerOriginalRankedHistoryWire =
      originalRankedHistoryTableWord h graph arrivals++originalRankedHistoryRowsBoundary::originalRankedHistoryRequests input := by
  simp only [originalRankedHistoryRowsInput,encodeSteinerUnaryRankedHistoryRows,List.map_append,List.map_cons,
    originalRankedHistoryTableWord,originalRankedHistoryCapacityReply,steinerUnaryForestOriginalCapacityCellsAnswer_counted,List.map_map]
  rfl

private def originalRankedHistoryAssemble (table header requests : List OriginalRankedHistorySymbol) :
    OriginalRankedHistoryRun
      (originalRankedHistoryCfg (some (.move .reverseTable)) (originalRankedHistoryTapes [(22,table),(78,header),(79,requests.reverse)]))
      (originalRankedHistoryCfg (some (.rows OriginalRankedHistoryRows.main))
        (originalRankedHistoryTapes [(22,table++originalRankedHistoryRowsBoundary::requests),(78,header)]))
      (2*table.length+requests.length+3) := by
  let before := originalRankedHistoryTapes [(22,table),(78,header),(79,requests.reverse)]
  let saved := originalRankedHistoryTapes [(78,header),(79,requests.reverse),(80,table.reverse)]
  let suffix := originalRankedHistoryRowsBoundary::requests
  let restored := originalRankedHistoryTapes [(22,suffix),(78,header),(80,table.reverse)]
  let ready := originalRankedHistoryTapes [(22,table++suffix),(78,header)]
  let reverse := originalRankedHistoryTransfer .reverseTable
  let requestsPart := originalRankedHistoryTransfer .feedRequests
  let tablePart := originalRankedHistoryTransfer .feedTable
  have reverseShape : reverse.afterTapes table [] before = saved := by
    change Function.update (Function.update before (80 : Fin 81) ([]++table.reverse++before 80)) 22 [] = _
    have vacant : before 80 = [] := rfl
    rw [vacant,List.nil_append,List.append_nil]
    funext slot
    fin_cases slot <;> rfl
  have requestsShape : requestsPart.afterTapes requests.reverse [] saved = restored := by
    change Function.update (Function.update saved (22 : Fin 81)
      ([originalRankedHistoryRowsBoundary]++requests.reverse.reverse++saved 22)) 79 [] = _
    have vacant : saved 22 = [] := rfl
    rw [vacant,List.reverse_reverse,List.append_nil]
    funext slot
    fin_cases slot <;> rfl
  have tableShape : tablePart.afterTapes table.reverse [] restored = ready := by
    change Function.update (Function.update restored (22 : Fin 81) ([]++table.reverse.reverse++restored 22)) 80 [] = _
    have there : restored 22 = suffix := rfl
    rw [there,List.nil_append,List.reverse_reverse]
    funext slot
    fin_cases slot <;> rfl
  have save := originalRankedHistoryMoveAll reverse rfl table before saved rfl rfl reverseShape rfl
  have feedRequests := originalRankedHistoryMoveAll requestsPart rfl requests.reverse saved restored rfl rfl requestsShape rfl
  have feedTable := originalRankedHistoryMoveAll tablePart rfl table.reverse restored ready rfl rfl tableShape rfl
  have run := originalRankedHistoryThen (originalRankedHistoryThen save feedRequests) feedTable
  refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
  change table.length+1+(requests.reverse.length+1)+(table.reverse.length+1) ≤ 2*table.length+requests.length+3
  simp only [List.length_reverse]
  omega

private def originalRankedHistoryRowsReply {n : ℕ} (h : ℕ) (graph arrivals : List (Fin n × Fin n))
    (input : SteinerOriginalRankedHistoryInput) : List RankedWord :=
  steinerUnaryRankedHistoryRowsAnswer (steinerForestIntrinsicCapacityCells graph.toFinset h arrivals)
    (steinerForestNetworkSize n h) input.requests

private noncomputable def originalRankedHistoryRowsRun {n : ℕ} (h : ℕ) (graph arrivals : List (Fin n × Fin n))
    (input : SteinerOriginalRankedHistoryInput) :
    let raw := originalRankedHistoryRowsInput h graph arrivals input
    let reply := (originalRankedHistoryRowsReply h graph arrivals input).map steinerOriginalRankedHistoryWire
    let header := (originalRankedHistoryHeader input).reverse
    OriginalRankedHistoryRun
      (originalRankedHistoryCfg (some (.rows OriginalRankedHistoryRows.main))
        (originalRankedHistoryTapes [(22,raw.map steinerOriginalRankedHistoryWire),(78,header)]))
      (originalRankedHistoryCfg (some (.move .feedHeader)) (originalRankedHistoryTapes [(45,reply),(78,header)]))
      (steinerUnaryRankedHistoryRowsClock.eval raw.length) := by
  let raw := originalRankedHistoryRowsInput h graph arrivals input
  let reply := originalRankedHistoryRowsReply h graph arrivals input
  let header := (originalRankedHistoryHeader input).reverse
  let passive := originalRankedHistoryTapes [(78,header)]
  let returned := OriginalRankedHistoryLabel.move OriginalRankedHistoryMove.feedHeader
  have spare (slot : Fin 17) : passive (originalRankedHistoryRowsSlots slot) = [] := by
    fin_cases slot <;> rfl
  have first := StackIndexEmbedding.mountedReturn_mappedSingleton originalRankedHistoryRowsSlots originalRankedHistoryRowsTag
    returned passive spare (initList OriginalRankedHistoryRows raw) 0 raw (.rows OriginalRankedHistoryRows.main)
    originalRankedHistoryInitial rfl rfl (fun _ => rfl)
  have last := StackIndexEmbedding.mountedReturn_mappedSingleton originalRankedHistoryRowsSlots originalRankedHistoryRowsTag
    returned passive spare (haltList OriginalRankedHistoryRows reply) 16 reply returned
    originalRankedHistoryInitial rfl rfl (fun _ => rfl)
  have child : TM2OutputsInTime OriginalRankedHistoryRows raw (some reply) (steinerUnaryRankedHistoryRowsClock.eval raw.length) :=
    steinerUnaryRankedHistoryRowsMachine_run (steinerForestIntrinsicCapacityCells graph.toFinset h arrivals)
      (steinerForestNetworkSize n h) input.requests
  have run := StackIndexEmbedding.mountedReturn_run originalRankedHistoryRowsSlots originalRankedHistoryRowsTag
    returned passive (base := OriginalRankedHistoryRows.m) (host := originalRankedHistoryProgram) (fun _ => rfl) child
  rw [first,last] at run
  exact run

private def originalRankedHistoryScanInput {n : ℕ} (h : ℕ) (graph arrivals : List (Fin n × Fin n))
    (input : SteinerOriginalRankedHistoryInput) : List RankedWord :=
  encodeSteinerUnaryForestHistoryBitScan input.sampleTier input.tier input.state
    (originalRankedHistorySelectedRows h graph arrivals input)

private theorem originalRankedHistoryScanInput_parts {n : ℕ} (h : ℕ) (graph arrivals : List (Fin n × Fin n))
    (input : SteinerOriginalRankedHistoryInput) :
    (originalRankedHistoryScanInput h graph arrivals input).map steinerOriginalRankedHistoryWire =
      originalRankedHistoryHeader input++(originalRankedHistoryRowsReply h graph arrivals input).map steinerOriginalRankedHistoryWire := by
  simp only [originalRankedHistoryScanInput,originalRankedHistoryHeader,originalRankedHistoryRowsReply,
    steinerUnaryRankedHistoryRowsAnswer,originalRankedHistorySelectedRows,encodeSteinerUnaryForestHistoryBitScan,
    encodeSteinerUnaryForestHistoryBitScanRows,List.flatMap_nil,List.map_append,List.map_cons,List.map_nil,
    List.cons_append,List.append_assoc,List.nil_append]

private def originalRankedHistoryFeedHeader (header rows : List OriginalRankedHistorySymbol) :
    OriginalRankedHistoryRun
      (originalRankedHistoryCfg (some (.move .feedHeader)) (originalRankedHistoryTapes [(45,rows),(78,header.reverse)]))
      (originalRankedHistoryCfg (some (.scan OriginalRankedHistoryScan.main)) (originalRankedHistoryTapes [(45,header++rows)]))
      (header.length+1) := by
  let before := originalRankedHistoryTapes [(45,rows),(78,header.reverse)]
  let after := originalRankedHistoryTapes [(45,header++rows)]
  let feed := originalRankedHistoryTransfer .feedHeader
  have shape : feed.afterTapes header.reverse [] before = after := by
    change Function.update (Function.update before (45 : Fin 81) ([]++header.reverse.reverse++before 45)) 78 [] = _
    have there : before 45 = rows := rfl
    rw [there,List.nil_append,List.reverse_reverse]
    funext slot
    fin_cases slot <;> rfl
  have run := originalRankedHistoryMoveAll feed rfl header.reverse before after rfl rfl shape rfl
  rw [List.length_reverse] at run
  exact run

private noncomputable def originalRankedHistoryScanRun {n : ℕ} (h : ℕ) (graph arrivals : List (Fin n × Fin n))
    (input : SteinerOriginalRankedHistoryInput) :
    let raw := originalRankedHistoryScanInput h graph arrivals input
    let reply := steinerUnaryForestOriginalRankedHistoryAnswer h graph arrivals input
    OriginalRankedHistoryRun
      (originalRankedHistoryCfg (some (.scan OriginalRankedHistoryScan.main))
        (originalRankedHistoryTapes [(45,raw.map steinerOriginalRankedHistoryWire)]))
      (originalRankedHistoryCfg (some .finish) (originalRankedHistoryTapes [(22,reply)]))
      (11*raw.length^2+37*raw.length+2) := by
  let rows := originalRankedHistorySelectedRows h graph arrivals input
  let raw := originalRankedHistoryScanInput h graph arrivals input
  let reply := steinerUnaryForestHistoryBitScanAnswer input.sampleTier input.tier input.state rows
  let passive : Fin 81 → List OriginalRankedHistorySymbol := fun _ => []
  have first := StackIndexEmbedding.mountedReturn_mappedSingleton originalRankedHistoryScanSlots originalRankedHistoryScanTag
    .finish passive (fun _ => rfl) (initList OriginalRankedHistoryScan raw) 0 raw (.scan OriginalRankedHistoryScan.main)
    originalRankedHistoryInitial rfl rfl (fun _ => rfl)
  have last := StackIndexEmbedding.mountedReturn_mappedSingleton originalRankedHistoryScanSlots originalRankedHistoryScanTag
    .finish passive (fun _ => rfl) (haltList OriginalRankedHistoryScan reply) 6 reply .finish
    originalRankedHistoryInitial rfl rfl (fun _ => rfl)
  have child : TM2OutputsInTime OriginalRankedHistoryScan raw (some reply) (11*raw.length^2+37*raw.length+2) :=
    steinerUnaryForestHistoryBitScanMachine_run input.sampleTier input.tier input.state rows
  have run := StackIndexEmbedding.mountedReturn_run originalRankedHistoryScanSlots originalRankedHistoryScanTag
    .finish passive (base := OriginalRankedHistoryScan.m) (host := originalRankedHistoryProgram) (fun _ => rfl) child
  rw [first,last] at run
  exact run

private def originalRankedHistoryFinish (word : List OriginalRankedHistorySymbol) :
    OriginalRankedHistoryRun (originalRankedHistoryCfg (some .finish) (originalRankedHistoryTapes [(22,word)]))
      (haltList steinerUnaryForestOriginalRankedHistoryMachine word) 1 := by
  apply originalRankedHistoryOne
  change some (TM2.stepAux (originalRankedHistoryProgram .finish) originalRankedHistoryInitial _) = _
  apply congrArg some
  apply congrArg (TM2.Cfg.mk none originalRankedHistoryInitial)
  funext slot
  by_cases live : slot = 22
  · subst slot
    rfl
  · simp [originalRankedHistoryTapes,Function.update_of_ne,live]

private theorem originalRankedHistoryPolyMono (p : Polynomial ℕ) : Monotone p.eval := by
  intro small big order
  change p.eval small ≤ p.eval big
  rw [Polynomial.eval_eq_sum_range,Polynomial.eval_eq_sum_range]
  exact Finset.sum_le_sum (fun _ _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left order _))

private theorem originalRankedHistoryInputLength {n : ℕ} (h : ℕ) (graph arrivals : List (Fin n × Fin n))
    (input : SteinerOriginalRankedHistoryInput) :
    (encodeSteinerUnaryForestOriginalRankedHistory h graph arrivals input).length =
      (originalRankedHistoryHeader input).length+(originalRankedHistoryRequests input).length+2+
        (encodeSteinerUnaryForestOriginalCapacities h graph arrivals).length := by
  simp only [encodeSteinerUnaryForestOriginalRankedHistory,List.length_append,List.length_cons,List.length_map]
  omega

private noncomputable def originalRankedHistoryRowsInputFrame (h : ℕ) : Polynomial ℕ :=
  steinerUnaryForestOriginalCapacitiesFrame h+Polynomial.X+Polynomial.C 1

/-- The assembled row stream and the unchanged history header give a fixed-height frame bound. -/
noncomputable def steinerUnaryForestOriginalRankedHistoryFrame (h : ℕ) : Polynomial ℕ :=
  steinerUnaryRankedHistoryRowsFrame.comp (originalRankedHistoryRowsInputFrame h)+Polynomial.X

private theorem originalRankedHistoryTableLength {n : ℕ} (h : ℕ) (graph arrivals : List (Fin n × Fin n))
    (input : SteinerOriginalRankedHistoryInput) :
    (originalRankedHistoryTableWord h graph arrivals).length ≤
      (steinerUnaryForestOriginalCapacitiesFrame h).eval (encodeSteinerUnaryForestOriginalRankedHistory h graph arrivals input).length := by
  have bound := steinerUnaryForestOriginalCapacityCellsAnswer_length_le h graph arrivals
  have len := originalRankedHistoryInputLength h graph arrivals input
  have raw : (encodeSteinerUnaryForestOriginalCapacities h graph arrivals).length ≤
      (encodeSteinerUnaryForestOriginalRankedHistory h graph arrivals input).length := by omega
  simpa only [originalRankedHistoryTableWord,originalRankedHistoryCapacityReply,List.length_map] using
    bound.trans (originalRankedHistoryPolyMono _ raw)

private theorem originalRankedHistoryRowsInputLength {n : ℕ} (h : ℕ) (graph arrivals : List (Fin n × Fin n))
    (input : SteinerOriginalRankedHistoryInput) :
    (originalRankedHistoryRowsInput h graph arrivals input).length ≤
      (originalRankedHistoryRowsInputFrame h).eval (encodeSteinerUnaryForestOriginalRankedHistory h graph arrivals input).length := by
  have exactLen := congrArg List.length (originalRankedHistoryRowsInput_parts h graph arrivals input)
  simp only [List.length_map,List.length_append,List.length_cons] at exactLen
  have table := originalRankedHistoryTableLength h graph arrivals input
  have len := originalRankedHistoryInputLength h graph arrivals input
  simp only [originalRankedHistoryRowsInputFrame,Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_C]
  omega

private theorem originalRankedHistoryScanInputLength {n : ℕ} (h : ℕ) (graph arrivals : List (Fin n × Fin n))
    (input : SteinerOriginalRankedHistoryInput) :
    (originalRankedHistoryScanInput h graph arrivals input).length ≤
      (steinerUnaryForestOriginalRankedHistoryFrame h).eval (encodeSteinerUnaryForestOriginalRankedHistory h graph arrivals input).length := by
  let X := (encodeSteinerUnaryForestOriginalRankedHistory h graph arrivals input).length
  let rows := originalRankedHistoryRowsInput h graph arrivals input
  let reply := originalRankedHistoryRowsReply h graph arrivals input
  let limit := (originalRankedHistoryRowsInputFrame h).eval X
  have shape := congrArg List.length (originalRankedHistoryScanInput_parts h graph arrivals input)
  simp only [List.length_map,List.length_append] at shape
  have len := originalRankedHistoryInputLength h graph arrivals input
  have outputFits : reply.length ≤ steinerUnaryRankedHistoryRowsFrame.eval rows.length :=
    steinerUnaryRankedHistoryRowsAnswer_length_le (steinerForestIntrinsicCapacityCells graph.toFinset h arrivals)
      (steinerForestNetworkSize n h) input.requests
  have fits : rows.length ≤ limit := originalRankedHistoryRowsInputLength h graph arrivals input
  have bound : reply.length ≤ steinerUnaryRankedHistoryRowsFrame.eval limit :=
    outputFits.trans (originalRankedHistoryPolyMono _ fits)
  change (originalRankedHistoryScanInput h graph arrivals input).length =
    (originalRankedHistoryHeader input).length+reply.length at shape
  change (originalRankedHistoryScanInput h graph arrivals input).length ≤
    (steinerUnaryForestOriginalRankedHistoryFrame h).eval X
  simp only [steinerUnaryForestOriginalRankedHistoryFrame,Polynomial.eval_add,Polynomial.eval_comp,Polynomial.eval_X]
  change (originalRankedHistoryScanInput h graph arrivals input).length ≤ steinerUnaryRankedHistoryRowsFrame.eval limit+X
  omega

/-- The native answer is bounded by the same frame as the fully assembled history. -/
theorem steinerUnaryForestOriginalRankedHistoryAnswer_length_le {n : ℕ} (h : ℕ)
    (graph arrivals : List (Fin n × Fin n)) (input : SteinerOriginalRankedHistoryInput) :
    (steinerUnaryForestOriginalRankedHistoryAnswer h graph arrivals input).length ≤
      (steinerUnaryForestOriginalRankedHistoryFrame h).eval (encodeSteinerUnaryForestOriginalRankedHistory h graph arrivals input).length := by
  rw [steinerUnaryForestOriginalRankedHistoryAnswer,List.length_map]
  exact (steinerUnaryForestHistoryBitScanAnswer_length_le input.sampleTier input.tier input.state _).trans
    (originalRankedHistoryScanInputLength h graph arrivals input)

private noncomputable def originalRankedHistoryScanClock : Polynomial ℕ :=
  steinerUnaryForestHistoryBitScanMachine_polytime.time

private theorem originalRankedHistoryScanClock_eval (X : ℕ) :
    originalRankedHistoryScanClock.eval X = 11*X^2+37*X+2 := by
  simp only [originalRankedHistoryScanClock,steinerUnaryForestHistoryBitScanMachine_polytime,Polynomial.eval_add,
    Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_X,Polynomial.eval_C]

/-- One fixed-height polynomial for the original capacity solve, row extraction, and history scan. -/
noncomputable def steinerUnaryForestOriginalRankedHistoryClock (h : ℕ) : Polynomial ℕ :=
  steinerUnaryForestOriginalCapacityCellsClock h+
    steinerUnaryRankedHistoryRowsClock.comp (originalRankedHistoryRowsInputFrame h)+
    originalRankedHistoryScanClock.comp (steinerUnaryForestOriginalRankedHistoryFrame h)+
    Polynomial.C 2*steinerUnaryForestOriginalCapacitiesFrame h+Polynomial.C 2*Polynomial.X+Polynomial.C 7

/-- Execute the complete ranked history from one original trace, with the ranked draws supplied. -/
noncomputable def steinerUnaryForestOriginalRankedHistoryMachine_run {n : ℕ} (h : ℕ) (graph arrivals : List (Fin n × Fin n))
    (input : SteinerOriginalRankedHistoryInput) :
    let word := encodeSteinerUnaryForestOriginalRankedHistory h graph arrivals input
    TM2OutputsInTime steinerUnaryForestOriginalRankedHistoryMachine word
      (some (steinerUnaryForestOriginalRankedHistoryAnswer h graph arrivals input))
      ((steinerUnaryForestOriginalRankedHistoryClock h).eval word.length) := by
  let word := encodeSteinerUnaryForestOriginalRankedHistory h graph arrivals input
  let raw := encodeSteinerUnaryForestOriginalCapacities h graph arrivals
  let header := originalRankedHistoryHeader input
  let requests := originalRankedHistoryRequests input
  let table := originalRankedHistoryTableWord h graph arrivals
  let rowsInput := originalRankedHistoryRowsInput h graph arrivals input
  let rowsReply := originalRankedHistoryRowsReply h graph arrivals input
  let scanInput := originalRankedHistoryScanInput h graph arrivals input
  let output := steinerUnaryForestOriginalRankedHistoryAnswer h graph arrivals input
  have save := originalRankedHistorySave h graph arrivals input
  have capacity := originalRankedHistoryTableRun h graph arrivals header.reverse requests.reverse
  have assemble := originalRankedHistoryAssemble table header.reverse requests
  have rows := originalRankedHistoryRowsRun h graph arrivals input
  have feed := originalRankedHistoryFeedHeader header (rowsReply.map steinerOriginalRankedHistoryWire)
  have scan := originalRankedHistoryScanRun h graph arrivals input
  have finish := originalRankedHistoryFinish output
  change OriginalRankedHistoryRun
    (originalRankedHistoryCfg (some (.rows OriginalRankedHistoryRows.main))
      (originalRankedHistoryTapes [(22,rowsInput.map steinerOriginalRankedHistoryWire),(78,header.reverse)]))
    (originalRankedHistoryCfg (some (.move .feedHeader))
      (originalRankedHistoryTapes [(45,rowsReply.map steinerOriginalRankedHistoryWire),(78,header.reverse)])) _ at rows
  rw [originalRankedHistoryRowsInput_parts] at rows
  change OriginalRankedHistoryRun (originalRankedHistoryCfg (some (.scan OriginalRankedHistoryScan.main))
    (originalRankedHistoryTapes [(45,scanInput.map steinerOriginalRankedHistoryWire)]))
    (originalRankedHistoryCfg (some .finish) (originalRankedHistoryTapes [(22,output)])) _ at scan
  rw [originalRankedHistoryScanInput_parts] at scan
  have run := originalRankedHistoryThen
    (originalRankedHistoryThen (originalRankedHistoryThen save capacity) (originalRankedHistoryThen assemble rows))
    (originalRankedHistoryThen feed (originalRankedHistoryThen scan finish))
  have initial : initList steinerUnaryForestOriginalRankedHistoryMachine word =
      originalRankedHistoryCfg (some (.move .saveHeader)) (originalRankedHistoryTapes [(45,word)]) := by
    apply congrArg (TM2.Cfg.mk (some (OriginalRankedHistoryLabel.move .saveHeader)) originalRankedHistoryInitial)
    funext slot
    by_cases live : slot = 45
    · subst slot
      rfl
    · simp [originalRankedHistoryTapes,Function.update_of_ne,live]
  change EvalsToInTime _ (initList steinerUnaryForestOriginalRankedHistoryMachine word) (some (haltList _ output)) _
  rw [initial]
  refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
  let X := word.length
  let capacityClock := steinerUnaryForestOriginalCapacityCellsClock h
  let rowsLimit := (originalRankedHistoryRowsInputFrame h).eval X
  let scanLimit := (steinerUnaryForestOriginalRankedHistoryFrame h).eval X
  change header.length+requests.length+2+capacityClock.eval raw.length+
    (2*table.length+requests.length+3+steinerUnaryRankedHistoryRowsClock.eval rowsInput.length)+
    (header.length+1+((11*scanInput.length^2+37*scanInput.length+2)+1)) ≤ _
  have len : X = header.length+requests.length+2+raw.length := originalRankedHistoryInputLength h graph arrivals input
  have rawFits : raw.length ≤ X := by omega
  have capTime : capacityClock.eval raw.length ≤ capacityClock.eval X := originalRankedHistoryPolyMono _ rawFits
  have rowsFits : rowsInput.length ≤ rowsLimit := originalRankedHistoryRowsInputLength h graph arrivals input
  have rowsTime : steinerUnaryRankedHistoryRowsClock.eval rowsInput.length ≤
      steinerUnaryRankedHistoryRowsClock.eval rowsLimit := originalRankedHistoryPolyMono _ rowsFits
  have scanFits : scanInput.length ≤ scanLimit := originalRankedHistoryScanInputLength h graph arrivals input
  have scanTime : originalRankedHistoryScanClock.eval scanInput.length ≤ originalRankedHistoryScanClock.eval scanLimit :=
    originalRankedHistoryPolyMono _ scanFits
  rw [originalRankedHistoryScanClock_eval] at scanTime
  have tableFits : table.length ≤ (steinerUnaryForestOriginalCapacitiesFrame h).eval X :=
    originalRankedHistoryTableLength h graph arrivals input
  change _ ≤ (steinerUnaryForestOriginalRankedHistoryClock h).eval X
  simp only [steinerUnaryForestOriginalRankedHistoryClock,Polynomial.eval_add,Polynomial.eval_comp,
    Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X]
  change _ ≤ capacityClock.eval X+steinerUnaryRankedHistoryRowsClock.eval rowsLimit+
    originalRankedHistoryScanClock.eval scanLimit+2*(steinerUnaryForestOriginalCapacitiesFrame h).eval X+2*X+7
  omega

noncomputable def steinerUnaryForestOriginalRankedHistoryMachine_polytime (h : ℕ) :
    TM2ComputableInPolyTime
      (fun input : Σ n : ℕ, List (Fin n × Fin n) × List (Fin n × Fin n) × SteinerOriginalRankedHistoryInput =>
        encodeSteinerUnaryForestOriginalRankedHistory h input.2.1 input.2.2.1 input.2.2.2)
      id (fun input => steinerUnaryForestOriginalRankedHistoryAnswer h input.2.1 input.2.2.1 input.2.2.2) where
  tm := steinerUnaryForestOriginalRankedHistoryMachine
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time := steinerUnaryForestOriginalRankedHistoryClock h
  outputsFun input := by
    simpa only [Equiv.refl,id_eq,List.map_id_fun] using
      steinerUnaryForestOriginalRankedHistoryMachine_run h input.2.1 input.2.2.1 input.2.2.2

end OnlineReachabilityPreservers
