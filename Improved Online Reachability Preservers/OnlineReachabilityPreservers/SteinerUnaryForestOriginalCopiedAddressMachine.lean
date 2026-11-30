import Mathlib.Data.Fin.VecNotation
import OnlineReachabilityPreservers.SteinerStackMountedReturn
import OnlineReachabilityPreservers.SteinerUnaryForestCopiedAddressFrameMachine

/-! Run the graph dimensions and copied capacity address scan on one original leg. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev OriginalAddressSymbol := SteinerSeedLowCellLookupSymbol
private def originalAddressDivider : OriginalAddressSymbol := Sum.inl ()
private def originalAddressTally : OriginalAddressSymbol := Sum.inr (steinerGraphSeedWordSymbol (some true))
private def originalAddressTallies (n : ℕ) : List OriginalAddressSymbol := List.replicate n originalAddressTally

private def originalAddressGraph {n : ℕ} (graph : List (Fin n × Fin n)) : List OriginalAddressSymbol :=
  (encodeSteinerUnaryGraphHopCodes graph).map steinerForestSeedQueryDimensionWire

private def originalAddressDimensions (h : ℕ) {n : ℕ} (graph : List (Fin n × Fin n)) : List OriginalAddressSymbol :=
  (steinerUnaryGraphSeedHistoryDimensionsAnswer h graph).map steinerForestSeedQueryDimensionWire

/-- The input contains just the original graph word and the original leg coordinates. -/
def encodeSteinerUnaryForestOriginalCopiedAddress {n : ℕ} (graph : List (Fin n × Fin n))
    (coords : SteinerForestSeedLegCoordinates) : List SteinerSeedLowCellLookupSymbol :=
  originalAddressGraph graph++originalAddressDivider::encodeSteinerForestSeedLegCoordinates coords

private def originalAddressWidth (h : ℕ) {n : ℕ} (graph : List (Fin n × Fin n)) : ℕ := (forestScale graph.toFinset h).log2+1

private def originalAddressOperand (n h : ℕ) (coords : SteinerForestSeedLegCoordinates) : SteinerForestCopiedAddressInput :=
  ⟨heightLexBlockCount n h,n,coords.root,coords.side,coords.labels⟩

/-- The reusable unary proposal width and tier. -/
def steinerForestOriginalCopiedAddressControls (width tier : ℕ) : List OriginalAddressSymbol :=
  originalAddressTallies width++originalAddressDivider::(originalAddressTallies tier++[originalAddressDivider])

/-- The exact proposal width and tier precede the ordered copied capacity addresses. -/
def steinerUnaryForestOriginalCopiedAddressAnswer (h : ℕ) {n : ℕ} (graph : List (Fin n × Fin n))
    (coords : SteinerForestSeedLegCoordinates) : List SteinerSeedLowCellLookupSymbol :=
  steinerForestOriginalCopiedAddressControls (originalAddressWidth h graph) coords.tier++
    (steinerUnaryForestCopiedAddressAnswer h (originalAddressOperand n h coords)).map steinerForestCopiedAddressFrameWire

/-- For a canonical leg the returned addresses are those of its actual copied forest edges. -/
theorem steinerUnaryForestOriginalCopiedAddressAnswer_original (h : ℕ) {n : ℕ} (graph : List (Fin n × Fin n))
    (trial tier : ℕ) (root : Fin n) (side : Bool) (node : HeightNode (Fin n) h) :
    steinerUnaryForestOriginalCopiedAddressAnswer h graph ⟨trial,root.val,tier,side,node.val.map Fin.val⟩ =
      steinerForestOriginalCopiedAddressControls ((forestScale graph.toFinset h).log2+1) tier++
        ((encodeSteinerUnaryForestCopiedRankRows ((steinerForestAncestorAddresses root side node).map
          (fun row => (row.row,row.column)))).map Sum.inr).map steinerForestCopiedAddressFrameWire := by
  simp only [steinerUnaryForestOriginalCopiedAddressAnswer,originalAddressOperand,originalAddressWidth,steinerUnaryForestCopiedAddressAnswer_original]

private abbrev OriginalAddressDims (h : ℕ) := steinerUnaryGraphSeedHistoryDimensionsMachine h
private abbrev OriginalAddressFramer (h : ℕ) := steinerUnaryForestCopiedAddressFrameMachine h
private abbrev OriginalAddressScan := steinerUnaryForestCopiedAddressMachine
private abbrev OriginalAddressDimsLabel := (OriginalAddressDims 0).Λ
private abbrev OriginalAddressDimsRegister := (OriginalAddressDims 0).σ
private abbrev OriginalAddressFrameLabel := (OriginalAddressFramer 0).Λ
private abbrev OriginalAddressFrameRegister := (OriginalAddressFramer 0).σ
private abbrev OriginalAddressScanLabel := OriginalAddressScan.Λ
private abbrev OriginalAddressScanRegister := OriginalAddressScan.σ

private instance : Fintype OriginalAddressDimsLabel := (OriginalAddressDims 0).ΛFin
private instance : Fintype OriginalAddressDimsRegister := (OriginalAddressDims 0).σFin
private instance : Fintype OriginalAddressFrameLabel := (OriginalAddressFramer 0).ΛFin
private instance : Fintype OriginalAddressFrameRegister := (OriginalAddressFramer 0).σFin
private instance : Fintype OriginalAddressScanLabel := OriginalAddressScan.ΛFin
private instance : Fintype OriginalAddressScanRegister := OriginalAddressScan.σFin

private inductive OriginalAddressMove where
  | saveGraph | saveCoordinates | feedGraph | saveDimensions | feedCoordinates | feedDimensions
  | saveWidth | saveTier | emitControls
  deriving DecidableEq

private instance : Fintype OriginalAddressMove where
  elems := {.saveGraph,.saveCoordinates,.feedGraph,.saveDimensions,.feedCoordinates,.feedDimensions,.saveWidth,.saveTier,.emitControls}
  complete phase := by cases phase <;> decide

private inductive OriginalAddressLabel where
  | move (phase : OriginalAddressMove) | dimensions (label : OriginalAddressDimsLabel)
  | frame (label : OriginalAddressFrameLabel) | scan (label : OriginalAddressScanLabel)
  deriving Fintype

private abbrev OriginalAddressRegister :=
  Option OriginalAddressSymbol × OriginalAddressDimsRegister × OriginalAddressFrameRegister × OriginalAddressScanRegister
private abbrev OriginalAddressCode := StackMachineTag.Program (Fin 28) OriginalAddressSymbol OriginalAddressLabel OriginalAddressRegister

private def originalAddressRegister (seen : Option OriginalAddressSymbol) : OriginalAddressRegister :=
  (seen,(OriginalAddressDims 0).initialState,(OriginalAddressFramer 0).initialState,OriginalAddressScan.initialState)
private def originalAddressInitial := originalAddressRegister none

private def originalAddressDimsLabel : OriginalAddressLabel := .dimensions (OriginalAddressDims 0).main
private def originalAddressFrameLabel : OriginalAddressLabel := .frame (OriginalAddressFramer 0).main
private def originalAddressScanLabel : OriginalAddressLabel := .scan OriginalAddressScan.main

private def originalAddressDimsSlots : Fin 26 ↪ Fin 28 := Fin.castLEEmb (by decide)
private def originalAddressFrameSlots : Fin 9 ↪ Fin 28 := Fin.castLEEmb (by decide)
private def originalAddressScanSlots : Fin 20 ↪ Fin 28 :=
  (Fin.castLEEmb (by decide)).trans (Equiv.swap (17 : Fin 28) 7).toEmbedding

private def originalAddressReadGraph : OriginalAddressSymbol → Option SteinerUnaryCappedRowsSymbol
  | Sum.inr (Sum.inr (Sum.inl bit)) => some (Sum.inl bit)
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr word))) => some (Sum.inr word)
  | _ => none

private def originalAddressReadScan : OriginalAddressSymbol → Option SteinerForestCopiedAddressSymbol
  | Sum.inl mark => some (Sum.inl mark)
  | Sum.inr (Sum.inr (Sum.inl false)) => some (Sum.inr (Sum.inl ()))
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr word))) => some (Sum.inr (Sum.inr word))
  | _ => none

private def originalAddressDimsTag : StackMachineTag SteinerUnaryCappedRowsSymbol OriginalAddressSymbol OriginalAddressDimsLabel
    OriginalAddressLabel OriginalAddressDimsRegister OriginalAddressRegister where
  writeSymbol := steinerForestSeedQueryDimensionWire
  readSymbol := originalAddressReadGraph
  writeRegister r := (none,r,(OriginalAddressFramer 0).initialState,OriginalAddressScan.initialState)
  readRegister r := r.2.1
  writeLabel := .dimensions
  read_written_symbol a := by cases a <;> rfl
  read_written_register _ := rfl

private def originalAddressFrameTag : StackMachineTag OriginalAddressSymbol OriginalAddressSymbol OriginalAddressFrameLabel
    OriginalAddressLabel OriginalAddressFrameRegister OriginalAddressRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister r := (none,(OriginalAddressDims 0).initialState,r,OriginalAddressScan.initialState)
  readRegister r := r.2.2.1
  writeLabel := .frame
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def originalAddressScanTag : StackMachineTag SteinerForestCopiedAddressSymbol OriginalAddressSymbol OriginalAddressScanLabel
    OriginalAddressLabel OriginalAddressScanRegister OriginalAddressRegister where
  writeSymbol := steinerForestCopiedAddressFrameWire
  readSymbol := originalAddressReadScan
  writeRegister r := (none,(OriginalAddressDims 0).initialState,(OriginalAddressFramer 0).initialState,r)
  readRegister r := r.2.2.2
  writeLabel := .scan
  read_written_symbol a := by rcases a with a | (a | a) <;> rfl
  read_written_register _ := rfl

private def originalAddressTransfer (source destination : Fin 28) (apart : source ≠ destination) (delimiter : Option OriginalAddressSymbol)
    (insert : List OriginalAddressSymbol) (phase : OriginalAddressMove) (after : Option OriginalAddressLabel) :
    StackPrefixMove (Fin 28) OriginalAddressSymbol OriginalAddressLabel OriginalAddressRegister where
  source := source
  destination := destination
  apart := apart
  delimiter := delimiter
  insert := insert
  again := .move phase
  after := after
  initial := originalAddressInitial
  record := originalAddressRegister
  read := Prod.fst
  read_record _ := rfl

private def originalAddressMove : OriginalAddressMove → StackPrefixMove (Fin 28) OriginalAddressSymbol OriginalAddressLabel OriginalAddressRegister
  | .saveGraph => originalAddressTransfer 5 27 (by decide) (some originalAddressDivider) [] .saveGraph (some (.move .saveCoordinates))
  | .saveCoordinates => originalAddressTransfer 5 26 (by decide) none [] .saveCoordinates (some (.move .feedGraph))
  | .feedGraph => originalAddressTransfer 27 5 (by decide) none [] .feedGraph (some originalAddressDimsLabel)
  | .saveDimensions => originalAddressTransfer 0 27 (by decide) none [] .saveDimensions (some (.move .feedCoordinates))
  | .feedCoordinates => originalAddressTransfer 26 0 (by decide) none [originalAddressDivider] .feedCoordinates (some (.move .feedDimensions))
  | .feedDimensions => originalAddressTransfer 27 0 (by decide) none [] .feedDimensions (some originalAddressFrameLabel)
  | .saveWidth => originalAddressTransfer 7 26 (by decide) (some originalAddressDivider) [originalAddressDivider] .saveWidth (some (.move .saveTier))
  | .saveTier => originalAddressTransfer 7 26 (by decide) (some originalAddressDivider) [originalAddressDivider] .saveTier (some originalAddressScanLabel)
  | .emitControls => originalAddressTransfer 26 0 (by decide) none [] .emitControls none

private def originalAddressProgram (h : ℕ) : OriginalAddressLabel → OriginalAddressCode
  | .move phase => (originalAddressMove phase).code
  | .dimensions label => StackIndexEmbedding.statement originalAddressDimsSlots
      (originalAddressDimsTag.returningStatement (.move .saveDimensions) ((OriginalAddressDims h).m label))
  | .frame label => StackIndexEmbedding.statement originalAddressFrameSlots
      (originalAddressFrameTag.returningStatement (.move .saveWidth) ((OriginalAddressFramer h).m label))
  | .scan label => StackIndexEmbedding.statement originalAddressScanSlots
      (originalAddressScanTag.returningStatement (.move .emitControls) (OriginalAddressScan.m label))

/-- Derive both counts, frame the scan, and return the copied address stream with the tier controls. -/
abbrev steinerUnaryForestOriginalCopiedAddressMachine (h : ℕ) : FinTM2 where
  K := Fin 28
  k₀ := 5
  k₁ := 0
  Γ _ := OriginalAddressSymbol
  Λ := OriginalAddressLabel
  σ := OriginalAddressRegister
  m := originalAddressProgram h
  main := .move .saveGraph
  initialState := originalAddressInitial

private def originalAddressTapes (fields : List (Fin 28 × List OriginalAddressSymbol)) : Fin 28 → List OriginalAddressSymbol :=
  fields.foldr (fun (slot,word) rest => Function.update rest slot word) (fun _ => [])

private def originalAddressCfg (h : ℕ) (label : Option OriginalAddressLabel) (fields : List (Fin 28 × List OriginalAddressSymbol)) :
    (steinerUnaryForestOriginalCopiedAddressMachine h).Cfg := ⟨label,originalAddressInitial,originalAddressTapes fields⟩

private abbrev OriginalAddressRun {h : ℕ} (first last : (steinerUnaryForestOriginalCopiedAddressMachine h).Cfg) (steps : ℕ) :=
  EvalsToInTime (steinerUnaryForestOriginalCopiedAddressMachine h).step first (some last) steps

private def originalAddressThen {h : ℕ} {a b c : (steinerUnaryForestOriginalCopiedAddressMachine h).Cfg} {x y : ℕ}
    (first : OriginalAddressRun (h := h) a b x) (last : OriginalAddressRun (h := h) b c y) : OriginalAddressRun (h := h) a c (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ first last

private def originalAddressMoveAll (h : ℕ) (phase : OriginalAddressMove) (word : List OriginalAddressSymbol)
    (before after : List (Fin 28 × List OriginalAddressSymbol)) (delimiter : (originalAddressMove phase).delimiter = none)
    (input : originalAddressTapes before (originalAddressMove phase).source = word)
    (shape : (originalAddressMove phase).afterTapes word [] (originalAddressTapes before) = originalAddressTapes after) :
    OriginalAddressRun (h := h) (originalAddressCfg h (some (.move phase)) before) (originalAddressCfg h (originalAddressMove phase).after after)
      (word.length+1) := by
  let part := originalAddressMove phase
  have label : part.again = .move phase := by cases phase <;> rfl
  have initial : part.initial = originalAddressInitial := by cases phase <;> rfl
  have entry : originalAddressProgram h part.again = part.code := by rw [label]; rfl
  have run := part.runAll (host := originalAddressProgram h) entry word (originalAddressTapes before) input delimiter
  rw [label,initial,show part.afterTapes _ _ _ = _ from shape] at run
  exact run

private def originalAddressSplit (h : ℕ) (phase : OriginalAddressMove) (word tail : List OriginalAddressSymbol)
    (before after : List (Fin 28 × List OriginalAddressSymbol))
    (delimiter : (originalAddressMove phase).delimiter = some originalAddressDivider) (clean : originalAddressDivider ∉ word)
    (input : originalAddressTapes before (originalAddressMove phase).source = word++originalAddressDivider::tail)
    (shape : (originalAddressMove phase).afterTapes word (originalAddressDivider::tail) (originalAddressTapes before) = originalAddressTapes after) :
    OriginalAddressRun (h := h) (originalAddressCfg h (some (.move phase)) before) (originalAddressCfg h (originalAddressMove phase).after after)
      (word.length+1) := by
  let part := originalAddressMove phase
  have label : part.again = .move phase := by cases phase <;> rfl
  have initial : part.initial = originalAddressInitial := by cases phase <;> rfl
  have entry : originalAddressProgram h part.again = part.code := by rw [label]; rfl
  have allowed (token : OriginalAddressSymbol) (mem : token ∈ word) : part.accept (some token) = true := by
    have ne : token ≠ originalAddressDivider := fun eq => clean (eq ▸ mem)
    simp [StackPrefixMove.accept,show part.delimiter = _ from delimiter,ne]
  have stop : part.accept (originalAddressDivider::tail).head? = false := by simp [StackPrefixMove.accept,show part.delimiter = _ from delimiter]
  have run := part.run (host := originalAddressProgram h) entry word (originalAddressDivider::tail) (originalAddressTapes before) input allowed stop
  rw [label,initial,show part.afterTapes _ _ _ = _ from shape] at run
  exact run

private def originalAddressPrepareGraph (h : ℕ) {n : ℕ} (graph : List (Fin n × Fin n)) (coords : SteinerForestSeedLegCoordinates) :
    let g := originalAddressGraph graph
    let co := encodeSteinerForestSeedLegCoordinates coords
    OriginalAddressRun (h := h) (originalAddressCfg h (some (.move .saveGraph)) [(5,encodeSteinerUnaryForestOriginalCopiedAddress graph coords)])
      (originalAddressCfg h (some originalAddressDimsLabel) [(5,g),(26,co.reverse)]) (2*g.length+co.length+3) := by
  let g := originalAddressGraph graph
  let co := encodeSteinerForestSeedLegCoordinates coords
  let start : List (Fin 28 × List OriginalAddressSymbol) := [(5,g++originalAddressDivider::co)]
  let saved : List (Fin 28 × List OriginalAddressSymbol) := [(5,co),(27,g.reverse)]
  let retained : List (Fin 28 × List OriginalAddressSymbol) := [(26,co.reverse),(27,g.reverse)]
  let ready : List (Fin 28 × List OriginalAddressSymbol) := [(5,g),(26,co.reverse)]
  have clean : originalAddressDivider ∉ g := by
    intro mem
    obtain ⟨code,_,eq⟩ := List.mem_map.mp mem
    cases code <;> cases eq
  have scan := originalAddressSplit h .saveGraph g co start saved rfl clean rfl (by
    change Function.update (Function.update (originalAddressTapes start) 27 ([]++g.reverse++[])) 5 co = _
    simp only [List.nil_append,List.append_nil]
    funext slot; fin_cases slot <;> rfl)
  have hold := originalAddressMoveAll h .saveCoordinates co saved retained rfl rfl (by
    change Function.update (Function.update (originalAddressTapes saved) 26 ([]++co.reverse++[])) 5 [] = _
    simp only [List.nil_append,List.append_nil]
    funext slot; fin_cases slot <;> rfl)
  have feed := originalAddressMoveAll h .feedGraph g.reverse retained ready rfl rfl (by
    change Function.update (Function.update (originalAddressTapes retained) 5 ([]++g.reverse.reverse++[])) 27 [] = _
    simp only [List.nil_append,List.append_nil,List.reverse_reverse]
    funext slot; fin_cases slot <;> rfl)
  have run := originalAddressThen (originalAddressThen scan hold) feed
  refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
  change g.length+1+(co.length+1)+(g.reverse.length+1) ≤ 2*g.length+co.length+3
  simp only [List.length_reverse]
  omega

private noncomputable def originalAddressRunDimensions (h : ℕ) {n : ℕ} (graph : List (Fin n × Fin n)) (coords : List OriginalAddressSymbol) :
    let raw := encodeSteinerUnaryGraphHopCodes graph
    OriginalAddressRun (h := h) (originalAddressCfg h (some originalAddressDimsLabel) [(5,originalAddressGraph graph),(26,coords)])
      (originalAddressCfg h (some (.move .saveDimensions)) [(0,originalAddressDimensions h graph),(26,coords)])
      ((steinerUnaryGraphSeedHistoryDimensionsClock h).eval raw.length) := by
  let raw := encodeSteinerUnaryGraphHopCodes graph
  let out := steinerUnaryGraphSeedHistoryDimensionsAnswer h graph
  let extra := originalAddressTapes [(26,coords)]
  let returned := OriginalAddressLabel.move .saveDimensions
  have spare (slot : Fin 26) : extra (originalAddressDimsSlots slot) = [] := by fin_cases slot <;> rfl
  have entered := StackIndexEmbedding.mountedReturn_mappedSingleton originalAddressDimsSlots originalAddressDimsTag returned extra spare
    (initList (OriginalAddressDims h) raw) 5 raw originalAddressDimsLabel originalAddressInitial rfl rfl (fun _ => rfl)
  have left := StackIndexEmbedding.mountedReturn_mappedSingleton originalAddressDimsSlots originalAddressDimsTag returned extra spare
    (haltList (OriginalAddressDims h) out) 0 out returned originalAddressInitial rfl rfl (fun _ => rfl)
  have child : TM2OutputsInTime (OriginalAddressDims h) raw (some out) ((steinerUnaryGraphSeedHistoryDimensionsClock h).eval raw.length) :=
    steinerUnaryGraphSeedHistoryDimensionsMachine_run h graph
  have run := StackIndexEmbedding.mountedReturn_run originalAddressDimsSlots originalAddressDimsTag returned extra
    (base := (OriginalAddressDims h).m) (host := originalAddressProgram h) (fun _ => rfl) child
  rw [entered,left] at run
  exact run

private def originalAddressPrepareFrame (h : ℕ) (dims coords : List OriginalAddressSymbol) :
    OriginalAddressRun (h := h) (originalAddressCfg h (some (.move .saveDimensions)) [(0,dims),(26,coords.reverse)])
      (originalAddressCfg h (some originalAddressFrameLabel) [(0,dims++originalAddressDivider::coords)]) (2*dims.length+coords.length+3) := by
  let start : List (Fin 28 × List OriginalAddressSymbol) := [(0,dims),(26,coords.reverse)]
  let saved : List (Fin 28 × List OriginalAddressSymbol) := [(26,coords.reverse),(27,dims.reverse)]
  let framed : List (Fin 28 × List OriginalAddressSymbol) := [(0,originalAddressDivider::coords),(27,dims.reverse)]
  let ready : List (Fin 28 × List OriginalAddressSymbol) := [(0,dims++originalAddressDivider::coords)]
  have save := originalAddressMoveAll h .saveDimensions dims start saved rfl rfl (by
    change Function.update (Function.update (originalAddressTapes start) 27 ([]++dims.reverse++[])) 0 [] = _
    simp only [List.nil_append,List.append_nil]
    funext slot; fin_cases slot <;> rfl)
  have coordsRun := originalAddressMoveAll h .feedCoordinates coords.reverse saved framed rfl rfl (by
    change Function.update (Function.update (originalAddressTapes saved) 0 ([originalAddressDivider]++coords.reverse.reverse++[])) 26 [] = _
    simp only [List.reverse_reverse,List.append_nil,List.singleton_append]
    funext slot; fin_cases slot <;> rfl)
  have feed := originalAddressMoveAll h .feedDimensions dims.reverse framed ready rfl rfl (by
    change Function.update (Function.update (originalAddressTapes framed) 0 ([]++dims.reverse.reverse++originalAddressDivider::coords)) 27 [] = _
    simp only [List.nil_append,List.reverse_reverse]
    funext slot; fin_cases slot <;> rfl)
  have run := originalAddressThen (originalAddressThen save coordsRun) feed
  refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
  simp only [List.length_reverse]
  omega

private def originalAddressFrameInput (h : ℕ) {n : ℕ} (graph : List (Fin n × Fin n))
    (coords : SteinerForestSeedLegCoordinates) : List OriginalAddressSymbol :=
  originalAddressDimensions h graph++originalAddressDivider::encodeSteinerForestSeedLegCoordinates coords

private def originalAddressFramed (h : ℕ) {n : ℕ} (graph : List (Fin n × Fin n))
    (coords : SteinerForestSeedLegCoordinates) : List OriginalAddressSymbol :=
  steinerUnaryForestCopiedAddressFrameAnswer h (heightLexBlockCount n h) n (originalAddressWidth h graph) coords

private noncomputable def originalAddressRunFrame (h : ℕ) {n : ℕ} (graph : List (Fin n × Fin n)) (coords : SteinerForestSeedLegCoordinates) :
    let raw := originalAddressFrameInput h graph coords
    OriginalAddressRun (h := h) (originalAddressCfg h (some originalAddressFrameLabel) [(0,raw)])
      (originalAddressCfg h (some (.move .saveWidth)) [(7,originalAddressFramed h graph coords)])
      (steinerUnaryForestCopiedAddressFrameClock.eval raw.length) := by
  let raw := originalAddressFrameInput h graph coords
  let out := originalAddressFramed h graph coords
  let extra := originalAddressTapes []
  let returned := OriginalAddressLabel.move .saveWidth
  have spare (slot : Fin 9) : extra (originalAddressFrameSlots slot) = [] := rfl
  have entered := StackIndexEmbedding.mountedReturn_singleton originalAddressFrameSlots originalAddressFrameTag returned extra spare rfl
    (initList (OriginalAddressFramer h) raw) 0 raw originalAddressFrameLabel originalAddressInitial rfl rfl (fun _ => rfl)
  have left := StackIndexEmbedding.mountedReturn_singleton originalAddressFrameSlots originalAddressFrameTag returned extra spare rfl
    (haltList (OriginalAddressFramer h) out) 7 out returned originalAddressInitial rfl rfl (fun _ => rfl)
  have child : TM2OutputsInTime (OriginalAddressFramer h) raw (some out) (steinerUnaryForestCopiedAddressFrameClock.eval raw.length) :=
    steinerUnaryForestCopiedAddressFrameMachine_run_graph h graph coords
  have run := StackIndexEmbedding.mountedReturn_run originalAddressFrameSlots originalAddressFrameTag returned extra
    (base := (OriginalAddressFramer h).m) (host := originalAddressProgram h) (fun _ => rfl) child
  rw [entered,left] at run
  exact run

private theorem originalAddressFrameParts (h : ℕ) {n : ℕ} (graph : List (Fin n × Fin n)) (coords : SteinerForestSeedLegCoordinates) :
    originalAddressFramed h graph coords = steinerForestOriginalCopiedAddressControls (originalAddressWidth h graph) coords.tier++
      (encodeSteinerUnaryForestCopiedAddress h (originalAddressOperand n h coords)).map steinerForestCopiedAddressFrameWire := by
  let widthWord := originalAddressTallies (originalAddressWidth h graph)
  let tierWord := originalAddressTallies coords.tier
  let payload := (encodeSteinerUnaryForestCopiedAddress h (originalAddressOperand n h coords)).map steinerForestCopiedAddressFrameWire
  change widthWord++originalAddressDivider::(tierWord++originalAddressDivider::payload) =
    (widthWord++originalAddressDivider::(tierWord++[originalAddressDivider]))++payload
  simp only [List.append_assoc,List.cons_append,List.nil_append]

private theorem originalAddressTallyReverse (n : ℕ) : (originalAddressTallies n).reverse = originalAddressTallies n := by
  simp only [originalAddressTallies,List.reverse_replicate]

private def originalAddressSaveControls (h width tier : ℕ) (payload : List OriginalAddressSymbol) :
    let control := steinerForestOriginalCopiedAddressControls width tier
    OriginalAddressRun (h := h) (originalAddressCfg h (some (.move .saveWidth)) [(7,control++payload)])
      (originalAddressCfg h (some originalAddressScanLabel) [(7,payload),(26,control.reverse)]) (control.length) := by
  let w := originalAddressTallies width
  let t := originalAddressTallies tier
  let control := steinerForestOriginalCopiedAddressControls width tier
  let start : List (Fin 28 × List OriginalAddressSymbol) := [(7,w++originalAddressDivider::(t++originalAddressDivider::payload))]
  let saved : List (Fin 28 × List OriginalAddressSymbol) := [(7,t++originalAddressDivider::payload),(26,originalAddressDivider::w)]
  let ready : List (Fin 28 × List OriginalAddressSymbol) := [(7,payload),(26,originalAddressDivider::t++originalAddressDivider::w)]
  have clean (n : ℕ) : originalAddressDivider ∉ originalAddressTallies n := by
    intro mem
    have eq : originalAddressDivider = originalAddressTally := List.eq_of_mem_replicate mem
    cases eq
  have saveWidth := originalAddressSplit h .saveWidth w (t++originalAddressDivider::payload) start saved rfl (clean width) rfl (by
    change Function.update (Function.update (originalAddressTapes start) 26 ([originalAddressDivider]++w.reverse++[])) 7
      (t++originalAddressDivider::payload) = _
    simp only [List.append_nil,List.singleton_append,show w.reverse = w from originalAddressTallyReverse width]
    funext slot; fin_cases slot <;> rfl)
  have saveTier := originalAddressSplit h .saveTier t payload saved ready rfl (clean tier) rfl (by
    change Function.update (Function.update (originalAddressTapes saved) 26
      ([originalAddressDivider]++t.reverse++originalAddressDivider::w)) 7 payload = _
    simp only [List.singleton_append,show t.reverse = t from originalAddressTallyReverse tier]
    funext slot; fin_cases slot <;> rfl)
  have run := originalAddressThen saveWidth saveTier
  have full : control++payload = w++originalAddressDivider::(t++originalAddressDivider::payload) := by
    simp only [control,steinerForestOriginalCopiedAddressControls,w,t,List.append_assoc,List.cons_append,List.nil_append]
  have reversed : control.reverse = originalAddressDivider::t++originalAddressDivider::w := by
    simp only [control,steinerForestOriginalCopiedAddressControls,List.reverse_append,List.reverse_cons,List.reverse_nil,List.nil_append,
      originalAddressTallyReverse,w,t,List.append_assoc,List.cons_append]
  change OriginalAddressRun (h := h) (originalAddressCfg h (some (.move .saveWidth)) [(7,_)])
    (originalAddressCfg h (some originalAddressScanLabel) [(7,payload),(26,_)]) _ at run
  rw [← full,← reversed] at run
  refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
  change w.length+1+(t.length+1) ≤ control.length
  simp only [control,steinerForestOriginalCopiedAddressControls,w,t,List.length_append,List.length_cons,List.length_nil]
  omega

private noncomputable def originalAddressRunScan (h : ℕ) (input : SteinerForestCopiedAddressInput) (archive : List OriginalAddressSymbol) :
    let raw := encodeSteinerUnaryForestCopiedAddress h input
    let out := steinerUnaryForestCopiedAddressAnswer h input
    OriginalAddressRun (h := h) (originalAddressCfg h (some originalAddressScanLabel) [(7,raw.map steinerForestCopiedAddressFrameWire),(26,archive)])
      (originalAddressCfg h (some (.move .emitControls)) [(0,out.map steinerForestCopiedAddressFrameWire),(26,archive)])
      ((steinerUnaryForestCopiedAddressClock h).eval raw.length) := by
  let raw := encodeSteinerUnaryForestCopiedAddress h input
  let out := steinerUnaryForestCopiedAddressAnswer h input
  let extra := originalAddressTapes [(26,archive)]
  let returned := OriginalAddressLabel.move .emitControls
  have spare (slot : Fin 20) : extra (originalAddressScanSlots slot) = [] := by fin_cases slot <;> rfl
  have entered := StackIndexEmbedding.mountedReturn_mappedSingleton originalAddressScanSlots originalAddressScanTag returned extra spare
    (initList OriginalAddressScan raw) 17 raw originalAddressScanLabel originalAddressInitial rfl rfl (fun _ => rfl)
  have left := StackIndexEmbedding.mountedReturn_mappedSingleton originalAddressScanSlots originalAddressScanTag returned extra spare
    (haltList OriginalAddressScan out) 0 out returned originalAddressInitial rfl rfl (fun _ => rfl)
  have child : TM2OutputsInTime OriginalAddressScan raw (some out) ((steinerUnaryForestCopiedAddressClock h).eval raw.length) :=
    steinerUnaryForestCopiedAddressMachine_run h input
  have run := StackIndexEmbedding.mountedReturn_run originalAddressScanSlots originalAddressScanTag returned extra
    (base := OriginalAddressScan.m) (host := originalAddressProgram h) (fun _ => rfl) child
  rw [entered,left] at run
  exact run

private def originalAddressEmitControls (h : ℕ) (control out : List OriginalAddressSymbol) :
    OriginalAddressRun (h := h) (originalAddressCfg h (some (.move .emitControls)) [(0,out),(26,control.reverse)])
      (originalAddressCfg h none [(0,control++out)]) (control.length+1) := by
  have run := originalAddressMoveAll h .emitControls control.reverse [(0,out),(26,control.reverse)] [(0,control++out)] rfl rfl (by
    change Function.update (Function.update (originalAddressTapes [(0,out),(26,control.reverse)]) 0 ([]++control.reverse.reverse++out)) 26 [] = _
    simp only [List.nil_append,List.reverse_reverse]
    funext slot; fin_cases slot <;> rfl)
  simpa only [List.length_reverse,show (originalAddressMove .emitControls).after = none from rfl] using run

private theorem originalAddressPolyMono (p : Polynomial ℕ) : Monotone p.eval := by
  intro a b smaller
  change p.eval a ≤ p.eval b
  rw [Polynomial.eval_eq_sum_range,Polynomial.eval_eq_sum_range]
  exact Finset.sum_le_sum (fun _ _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left smaller _))

private theorem originalAddressRawSize {n : ℕ} (graph : List (Fin n × Fin n)) (coords : SteinerForestSeedLegCoordinates) :
    (encodeSteinerUnaryForestOriginalCopiedAddress graph coords).length =
      (originalAddressGraph graph).length+(encodeSteinerForestSeedLegCoordinates coords).length+1 := by
  simp only [encodeSteinerUnaryForestOriginalCopiedAddress,List.length_append,List.length_cons]
  omega

private theorem originalAddressDimensions_length_le (h : ℕ) {n : ℕ} (graph : List (Fin n × Fin n)) (coords : SteinerForestSeedLegCoordinates) :
    (originalAddressDimensions h graph).length ≤ (steinerUnaryGraphSeedHistoryDimensionsFrame h).eval
      (encodeSteinerUnaryForestOriginalCopiedAddress graph coords).length := by
  have small : (encodeSteinerUnaryGraphHopCodes graph).length ≤ (encodeSteinerUnaryForestOriginalCopiedAddress graph coords).length := by
    rw [originalAddressRawSize,originalAddressGraph,List.length_map]
    omega
  simp only [originalAddressDimensions,List.length_map]
  exact (steinerUnaryGraphSeedHistoryDimensionsAnswer_length_le h graph).trans (originalAddressPolyMono _ small)

private noncomputable def originalAddressFramerInputFrame (h : ℕ) : Polynomial ℕ :=
  steinerUnaryGraphSeedHistoryDimensionsFrame h+Polynomial.X+Polynomial.C 1

private theorem originalAddressFrameInput_length_le (h : ℕ) {n : ℕ} (graph : List (Fin n × Fin n)) (coords : SteinerForestSeedLegCoordinates) :
    (originalAddressFrameInput h graph coords).length ≤ (originalAddressFramerInputFrame h).eval
      (encodeSteinerUnaryForestOriginalCopiedAddress graph coords).length := by
  have dimSize := originalAddressDimensions_length_le h graph coords
  have rawSize := originalAddressRawSize graph coords
  simp only [originalAddressFrameInput,originalAddressFramerInputFrame,List.length_append,List.length_cons,
    Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_C]
  omega

private noncomputable def originalAddressPacketFrame (h : ℕ) : Polynomial ℕ :=
  originalAddressFramerInputFrame h+Polynomial.C (h+2)

private theorem originalAddressPacket_length_le (h : ℕ) {n : ℕ} (graph : List (Fin n × Fin n)) (coords : SteinerForestSeedLegCoordinates) :
    (steinerForestOriginalCopiedAddressControls (originalAddressWidth h graph) coords.tier).length+
      (encodeSteinerUnaryForestCopiedAddress h (originalAddressOperand n h coords)).length ≤
      (originalAddressPacketFrame h).eval (encodeSteinerUnaryForestOriginalCopiedAddress graph coords).length := by
  have shaped := congrArg List.length (originalAddressFrameParts h graph coords)
  simp only [List.length_append,List.length_map] at shaped
  have framed := steinerUnaryForestCopiedAddressFrameAnswer_length_le h (heightLexBlockCount n h) n graph.toFinset.card (originalAddressWidth h graph) coords
  change (originalAddressFramed h graph coords).length ≤
    (encodeSteinerUnaryForestSeedQueryFrame (heightLexBlockCount n h) n graph.toFinset.card ((forestScale graph.toFinset h).log2+1) coords).length+h+2 at framed
  rw [encodeSteinerUnaryForestSeedQueryFrame_graph] at framed
  change _ ≤ (originalAddressFrameInput h graph coords).length+h+2 at framed
  have before := originalAddressFrameInput_length_le h graph coords
  simp only [originalAddressPacketFrame,Polynomial.eval_add,Polynomial.eval_C]
  omega

/-- Charge the mounted native scans and the small framing transfers at their bounded tape sizes. -/
noncomputable def steinerUnaryForestOriginalCopiedAddressClock (h : ℕ) : Polynomial ℕ :=
  steinerUnaryGraphSeedHistoryDimensionsClock h+steinerUnaryForestCopiedAddressFrameClock.comp (originalAddressFramerInputFrame h)+
    (steinerUnaryForestCopiedAddressClock h).comp (originalAddressPacketFrame h)+
    Polynomial.C 2*(Polynomial.X+steinerUnaryGraphSeedHistoryDimensionsFrame h+originalAddressPacketFrame h)+Polynomial.C 7

/-- Run the complete copied-address calculation from the original graph and leg coordinates. -/
noncomputable def steinerUnaryForestOriginalCopiedAddressMachine_run (h : ℕ) {n : ℕ} (graph : List (Fin n × Fin n))
    (coords : SteinerForestSeedLegCoordinates) :
    let raw := encodeSteinerUnaryForestOriginalCopiedAddress graph coords
    let out := steinerUnaryForestOriginalCopiedAddressAnswer h graph coords
    TM2OutputsInTime (steinerUnaryForestOriginalCopiedAddressMachine h) raw (some out)
      ((steinerUnaryForestOriginalCopiedAddressClock h).eval raw.length) := by
  let raw := encodeSteinerUnaryForestOriginalCopiedAddress graph coords
  let out := steinerUnaryForestOriginalCopiedAddressAnswer h graph coords
  let X := raw.length
  let graphWord := originalAddressGraph graph
  let coordsWord := encodeSteinerForestSeedLegCoordinates coords
  let dims := originalAddressDimensions h graph
  let control := steinerForestOriginalCopiedAddressControls (originalAddressWidth h graph) coords.tier
  let operand := originalAddressOperand n h coords
  let scanRaw := encodeSteinerUnaryForestCopiedAddress h operand
  let scanOut := (steinerUnaryForestCopiedAddressAnswer h operand).map steinerForestCopiedAddressFrameWire
  have prepare := originalAddressPrepareGraph h graph coords
  have getDims := originalAddressRunDimensions h graph coordsWord.reverse
  have frameInput := originalAddressPrepareFrame h dims coordsWord
  have frame := originalAddressRunFrame h graph coords
  have split := originalAddressSaveControls h (originalAddressWidth h graph) coords.tier (scanRaw.map steinerForestCopiedAddressFrameWire)
  change OriginalAddressRun (h := h) (originalAddressCfg h (some (.move .saveWidth)) [(7,control++scanRaw.map steinerForestCopiedAddressFrameWire)])
    (originalAddressCfg h (some originalAddressScanLabel) [(7,scanRaw.map steinerForestCopiedAddressFrameWire),(26,control.reverse)]) control.length at split
  rw [← show originalAddressFramed h graph coords = control++scanRaw.map steinerForestCopiedAddressFrameWire from
    originalAddressFrameParts h graph coords] at split
  have scan := originalAddressRunScan h operand control.reverse
  have emit := originalAddressEmitControls h control scanOut
  have run := originalAddressThen (originalAddressThen (originalAddressThen (originalAddressThen (originalAddressThen
    (originalAddressThen prepare getDims) frameInput) frame) split) scan) emit
  have start : originalAddressCfg h (some (.move .saveGraph)) [(5,raw)] = initList (steinerUnaryForestOriginalCopiedAddressMachine h) raw := by
    apply congrArg (TM2.Cfg.mk (some (OriginalAddressLabel.move .saveGraph)) originalAddressInitial)
    funext slot; fin_cases slot <;> rfl
  have finish : originalAddressCfg h none [(0,out)] = haltList (steinerUnaryForestOriginalCopiedAddressMachine h) out := by
    apply congrArg (TM2.Cfg.mk none originalAddressInitial)
    funext slot; fin_cases slot <;> rfl
  change OriginalAddressRun (h := h) (originalAddressCfg h (some (.move .saveGraph)) [(5,raw)]) (originalAddressCfg h none [(0,out)]) _ at run
  rw [start,finish] at run
  have source : X = graphWord.length+coordsWord.length+1 := originalAddressRawSize graph coords
  have graphSize : (encodeSteinerUnaryGraphHopCodes graph).length = graphWord.length :=
    (List.length_map steinerForestSeedQueryDimensionWire).symm
  have dimTime : (steinerUnaryGraphSeedHistoryDimensionsClock h).eval (encodeSteinerUnaryGraphHopCodes graph).length ≤
      (steinerUnaryGraphSeedHistoryDimensionsClock h).eval X := originalAddressPolyMono _ (by omega)
  have frameTime : steinerUnaryForestCopiedAddressFrameClock.eval (originalAddressFrameInput h graph coords).length ≤
      steinerUnaryForestCopiedAddressFrameClock.eval ((originalAddressFramerInputFrame h).eval X) :=
    originalAddressPolyMono _ (originalAddressFrameInput_length_le h graph coords)
  have packet : control.length+scanRaw.length ≤ (originalAddressPacketFrame h).eval X := originalAddressPacket_length_le h graph coords
  have scanTime : (steinerUnaryForestCopiedAddressClock h).eval scanRaw.length ≤
      (steinerUnaryForestCopiedAddressClock h).eval ((originalAddressPacketFrame h).eval X) := originalAddressPolyMono _ (by omega)
  have dimSize : dims.length ≤ (steinerUnaryGraphSeedHistoryDimensionsFrame h).eval X := originalAddressDimensions_length_le h graph coords
  refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
  change 2*graphWord.length+coordsWord.length+3+(steinerUnaryGraphSeedHistoryDimensionsClock h).eval (encodeSteinerUnaryGraphHopCodes graph).length+
    (2*dims.length+coordsWord.length+3)+steinerUnaryForestCopiedAddressFrameClock.eval (originalAddressFrameInput h graph coords).length+
    control.length+(steinerUnaryForestCopiedAddressClock h).eval scanRaw.length+(control.length+1) ≤
      (steinerUnaryForestOriginalCopiedAddressClock h).eval X
  simp only [steinerUnaryForestOriginalCopiedAddressClock,Polynomial.eval_add,Polynomial.eval_comp,Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_C]
  omega

noncomputable def steinerUnaryForestOriginalCopiedAddressMachine_polytime (h : ℕ) :
    TM2ComputableInPolyTime
      (fun input : Σ n : ℕ, List (Fin n × Fin n) × SteinerForestSeedLegCoordinates =>
        encodeSteinerUnaryForestOriginalCopiedAddress input.2.1 input.2.2)
      id (fun input => steinerUnaryForestOriginalCopiedAddressAnswer h input.2.1 input.2.2) where
  tm := steinerUnaryForestOriginalCopiedAddressMachine h
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time := steinerUnaryForestOriginalCopiedAddressClock h
  outputsFun input := by
    simpa only [Equiv.refl,id_eq,List.map_id_fun] using steinerUnaryForestOriginalCopiedAddressMachine_run h input.2.1 input.2.2

noncomputable def steinerUnaryForestOriginalCopiedAddressFrame (h : ℕ) : Polynomial ℕ :=
  originalAddressPacketFrame h+(steinerUnaryForestCopiedAddressFrame h).comp (originalAddressPacketFrame h)

theorem steinerUnaryForestOriginalCopiedAddressAnswer_length_le (h : ℕ) {n : ℕ} (graph : List (Fin n × Fin n)) (coords : SteinerForestSeedLegCoordinates) :
    (steinerUnaryForestOriginalCopiedAddressAnswer h graph coords).length ≤
      (steinerUnaryForestOriginalCopiedAddressFrame h).eval (encodeSteinerUnaryForestOriginalCopiedAddress graph coords).length := by
  let X := (encodeSteinerUnaryForestOriginalCopiedAddress graph coords).length
  let P := (originalAddressPacketFrame h).eval X
  let operand := originalAddressOperand n h coords
  have packet : (steinerForestOriginalCopiedAddressControls (originalAddressWidth h graph) coords.tier).length+
      (encodeSteinerUnaryForestCopiedAddress h operand).length ≤ P := originalAddressPacket_length_le h graph coords
  have rawFits : (encodeSteinerUnaryForestCopiedAddress h operand).length ≤ P := by omega
  have outFits : (steinerUnaryForestCopiedAddressAnswer h operand).length ≤ (steinerUnaryForestCopiedAddressFrame h).eval P :=
    (steinerUnaryForestCopiedAddressAnswer_length_le h operand).trans (originalAddressPolyMono _ rawFits)
  simp only [steinerUnaryForestOriginalCopiedAddressAnswer,List.length_append,List.length_map,steinerUnaryForestOriginalCopiedAddressFrame,
    Polynomial.eval_add,Polynomial.eval_comp]
  change (steinerForestOriginalCopiedAddressControls _ _).length+(steinerUnaryForestCopiedAddressAnswer h operand).length ≤
    P+(steinerUnaryForestCopiedAddressFrame h).eval P
  omega

end OnlineReachabilityPreservers
