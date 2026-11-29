import OnlineReachabilityPreservers.SteinerUnaryForestRequestFramesMachine

/-! Produce the native weighted solver's three request fields from original terminal labels. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

/-- The weighted trace alphabet and the remaining native forest workspace symbols. -/
abbrev SteinerForestRequestPacketSymbol := SteinerWeightedSharedTraceSymbol ⊕ SteinerForestRequestFramesSymbol

private def requestPacketSeparatedEq {A : Type} (equal : DecidableEq A) : DecidableEq (Unit ⊕ A) :=
  @instDecidableEqSum Unit A inferInstance equal

instance instDecidableEqSteinerForestRequestPacketSymbol : DecidableEq SteinerForestRequestPacketSymbol := by
  haveI : DecidableEq SteinerForestRequestFramesSymbol := by
    haveI : DecidableEq SteinerForestPriceFramesSymbol := inferInstanceAs (DecidableEq (Unit ⊕ SteinerForestArcPriceSymbol))
    unfold SteinerForestRequestFramesSymbol
    infer_instance
  haveI : DecidableEq SteinerWeightedBootSymbol :=
    inferInstanceAs (DecidableEq (Unit ⊕ (SteinerAlignmentSymbol ⊕ Option Bool)))
  let seed : DecidableEq SteinerPreparedSeedSymbol := inferInstanceAs (DecidableEq (Bool ⊕ (Bool ⊕ Option Bool)))
  let graph : DecidableEq SteinerGraphSeedStartSymbol := requestPacketSeparatedEq seed
  let table : DecidableEq SteinerWeightedCapacityTableSymbol := requestPacketSeparatedEq graph
  let separated : DecidableEq SteinerWeightedStoredSeparatorSymbol := requestPacketSeparatedEq table
  let step : DecidableEq SteinerWeightedStoredStepSymbol := requestPacketSeparatedEq separated
  let loop : DecidableEq SteinerWeightedStoredLoopSymbol := requestPacketSeparatedEq step
  haveI : DecidableEq SteinerWeightedStoredTraceSymbol := requestPacketSeparatedEq loop
  haveI : DecidableEq SteinerWeightedSharedTraceSymbol :=
    inferInstanceAs (DecidableEq (Unit ⊕ (SteinerWeightedBootSymbol ⊕ SteinerWeightedStoredTraceSymbol)))
  unfold SteinerForestRequestPacketSymbol
  infer_instance

/-- A unary field of the chronological weighted solver's shared input format. -/
def steinerWeightedSharedTraceFieldSymbol (symbol : Option Bool) : SteinerWeightedSharedTraceSymbol :=
  steinerWeightedSharedTraceBootSymbol (.inr (.inr symbol))

private def requestPacketBoundary : SteinerForestRequestPacketSymbol := Sum.inl (Sum.inl ())
private def requestPacketUnary (symbol : Option Bool) : SteinerForestRequestPacketSymbol := Sum.inl (steinerWeightedSharedTraceFieldSymbol symbol)
private def requestPacketBit (bit : Bool) : SteinerForestRequestPacketSymbol := requestPacketUnary (some bit)

/-- Align unary rank fields and outer delimiters with their exact weighted trace symbols. -/
def steinerForestRequestPacketFrameSymbol : SteinerForestRequestFramesSymbol → SteinerForestRequestPacketSymbol
  | .inl () => requestPacketBoundary
  | .inr (.inr (.inr (.inr (.inr value)))) => requestPacketUnary value
  | symbol => Sum.inr symbol

private def requestPacketReadFrame : SteinerForestRequestPacketSymbol → Option SteinerForestRequestFramesSymbol
  | .inl (.inl ()) => some (Sum.inl ())
  | .inl (.inr (.inl (.inr (.inr value)))) => some (Sum.inr (steinerForestPriceFramesRowSymbol value))
  | .inr symbol => some symbol
  | _ => none

private def requestPacketReadBool : SteinerForestRequestPacketSymbol → Option Bool
  | .inl (.inr (.inl (.inr (.inr (some bit))))) => some bit
  | _ => none

private theorem requestPacketReadFrame_write (symbol : SteinerForestRequestFramesSymbol) :
    requestPacketReadFrame (steinerForestRequestPacketFrameSymbol symbol) = some symbol := by
  unfold steinerForestRequestPacketFrameSymbol
  split <;> rfl

/-- A single request in the exact byte order consumed by the native shared weighted trace. -/
def encodeSteinerUnaryWeightedSharedTraceRequest {n : ℕ} (request : WeightedNetworkRequestRows (Fin n)) :
    List SteinerWeightedSharedTraceSymbol :=
  let field (word : List (Option Bool)) := word.map steinerWeightedSharedTraceFieldSymbol++[Sum.inl ()]
  field (List.replicate request.source.val (some true))++field (List.replicate request.target.val (some true))++
    field (encodeSteinerUnaryArcRows (request.free.map steinerUnaryArcValues))

/-- Appending demand words to the shared suffix preserves the solver's exact chronological encoding. -/
theorem encodeSteinerUnaryWeightedSharedTraceSuffix_requests {n : ℕ} (arcs : List (Fin n × Fin n))
    (requests : List (WeightedNetworkRequestRows (Fin n))) :
    encodeSteinerUnaryWeightedSharedTraceSuffix arcs requests = encodeSteinerUnaryWeightedSharedTraceSuffix arcs []++
      requests.flatMap encodeSteinerUnaryWeightedSharedTraceRequest := by
  simp only [encodeSteinerUnaryWeightedSharedTraceSuffix,List.flatMap_nil,List.append_nil,List.cons_append,List.append_assoc]
  rfl

/-- Retag the original request and the stored intrinsic column for the composed machine. -/
def encodeSteinerUnaryForestRequestPacketFields (height vertices : ℕ) (request : Fin vertices × Fin vertices)
    (flags : List Bool) : List SteinerForestRequestPacketSymbol :=
  (encodeSteinerUnaryForestRequestFrames height vertices request flags).map steinerForestRequestPacketFrameSymbol

/-- Supply the original request once, with the exact stored intrinsic flags of its graph. -/
noncomputable def encodeSteinerUnaryForestRequestPacket {n : ℕ} (G : Arcs (Fin n)) (height : ℕ)
    (request : Fin n × Fin n) : List SteinerForestRequestPacketSymbol :=
  encodeSteinerUnaryForestRequestPacketFields height n request
    (steinerForestZeroPriceFlags (steinerForestOrderedCopiedWeights G height))

/-- The source rank, sink rank and free list are precisely the corresponding weighted request. -/
noncomputable def steinerUnaryForestRequestPacketAnswer {n : ℕ} (G : Arcs (Fin n)) (height : ℕ)
    (request : Fin n × Fin n) : List SteinerForestRequestPacketSymbol :=
  (encodeSteinerUnaryWeightedSharedTraceRequest (steinerUnaryForestWeightedRequest G height request)).map Sum.inl

private abbrev RequestPacketFrame := steinerUnaryForestRequestFramesMachine
private abbrev RequestPacketRank := steinerUnaryForestTerminalRankMachine
private abbrev RequestPacketFree := steinerUnaryForestRequestFreeMachine
private instance : Fintype RequestPacketFrame.Λ := RequestPacketFrame.ΛFin
private instance : Fintype RequestPacketFrame.σ := RequestPacketFrame.σFin
private instance : Fintype RequestPacketRank.Λ := RequestPacketRank.ΛFin
private instance : Fintype RequestPacketRank.σ := RequestPacketRank.σFin
private instance : Fintype RequestPacketFree.Λ := RequestPacketFree.ΛFin
private instance : Fintype RequestPacketFree.σ := RequestPacketFree.σFin

private inductive RequestPacketLabel where
  | frame (state : RequestPacketFrame.Λ)
  | openRank (outward : Bool) | restoreRank (outward : Bool) | rank (outward : Bool) (state : RequestPacketRank.Λ)
  | saveRank (outward : Bool) | openFree | restoreFree | free (state : RequestPacketFree.Λ)
  | seedOutput | reverseFree | packFree | packTarget | packSource
  deriving Fintype

private abbrev RequestPacketRegister := Option SteinerForestRequestPacketSymbol × RequestPacketFrame.σ × RequestPacketRank.σ × RequestPacketFree.σ
private abbrev RequestPacketCode := StackMachineTag.Program (Fin 38) SteinerForestRequestPacketSymbol RequestPacketLabel RequestPacketRegister
private abbrev RequestPacketTapes := Fin 38 → List SteinerForestRequestPacketSymbol

private def requestPacketRecord (seen : Option SteinerForestRequestPacketSymbol) : RequestPacketRegister :=
  (seen,RequestPacketFrame.initialState,RequestPacketRank.initialState,RequestPacketFree.initialState)
private def requestPacketInitial := requestPacketRecord none

private def requestPacketFrameSlots : Fin 8 ↪ Fin 38 := Fin.castLEEmb (by decide)
private def requestPacketRankSlots : Fin 11 ↪ Fin 38 where
  toFun port := ⟨port.val+8,by have := port.isLt; omega⟩
  inj' := by intro a b equal; apply Fin.ext; have := congrArg Fin.val equal; dsimp at this; omega
private def requestPacketFreeSlots : Fin 34 ↪ Fin 38 := Fin.castLEEmb (by decide)

private def requestPacketFrameTag : StackMachineTag SteinerForestRequestFramesSymbol SteinerForestRequestPacketSymbol
    RequestPacketFrame.Λ RequestPacketLabel RequestPacketFrame.σ RequestPacketRegister where
  writeSymbol := steinerForestRequestPacketFrameSymbol
  readSymbol := requestPacketReadFrame
  writeLabel := .frame
  writeRegister state := (none,state,RequestPacketRank.initialState,RequestPacketFree.initialState)
  readRegister state := state.2.1
  read_written_symbol := requestPacketReadFrame_write
  read_written_register _ := rfl

private def requestPacketRankTag (outward : Bool) : StackMachineTag Bool SteinerForestRequestPacketSymbol
    RequestPacketRank.Λ RequestPacketLabel RequestPacketRank.σ RequestPacketRegister where
  writeSymbol := requestPacketBit
  readSymbol := requestPacketReadBool
  writeLabel := .rank outward
  writeRegister state := (none,RequestPacketFrame.initialState,state,RequestPacketFree.initialState)
  readRegister state := state.2.2.1
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def requestPacketFreeTag : StackMachineTag SteinerForestRequestFramesSymbol SteinerForestRequestPacketSymbol
    RequestPacketFree.Λ RequestPacketLabel RequestPacketFree.σ RequestPacketRegister where
  writeSymbol := steinerForestRequestPacketFrameSymbol
  readSymbol := requestPacketReadFrame
  writeLabel := .free
  writeRegister state := (none,RequestPacketFrame.initialState,RequestPacketRank.initialState,state)
  readRegister state := state.2.2.2
  read_written_symbol := requestPacketReadFrame_write
  read_written_register _ := rfl

private def requestPacketMove (source destination : Fin 38) (apart : source ≠ destination)
    (delimiter : Option SteinerForestRequestPacketSymbol) (insert : List SteinerForestRequestPacketSymbol)
    (again : RequestPacketLabel) (after : Option RequestPacketLabel) :
    StackPrefixMove (Fin 38) SteinerForestRequestPacketSymbol RequestPacketLabel RequestPacketRegister where
  source := source
  destination := destination
  apart := apart
  delimiter := delimiter
  insert := insert
  again := again
  after := after
  initial := requestPacketInitial
  record := requestPacketRecord
  read := Prod.fst
  read_record _ := rfl

private def requestPacketOpenRank (outward : Bool) :=
  requestPacketMove 7 34 (by decide) (some requestPacketBoundary) [] (.openRank outward) (some (.restoreRank outward))
private def requestPacketRestoreRank (outward : Bool) :=
  requestPacketMove 34 16 (by decide) none [] (.restoreRank outward) (some (.rank outward RequestPacketRank.main))
private def requestPacketRankArchive (outward : Bool) : Fin 38 := if outward then 36 else 35
private def requestPacketAfterRank (outward : Bool) : RequestPacketLabel := if outward then .openFree else .openRank true
private def requestPacketSaveRank (outward : Bool) :=
  requestPacketMove 12 (requestPacketRankArchive outward) (by cases outward <;> decide) none [] (.saveRank outward) (some (requestPacketAfterRank outward))
private def requestPacketOpenFree := requestPacketMove 7 34 (by decide) none [] .openFree (some .restoreFree)
private def requestPacketRestoreFree := requestPacketMove 34 30 (by decide) none [] .restoreFree (some (.free RequestPacketFree.main))
private def requestPacketReverseFree := requestPacketMove 6 34 (by decide) none [] .reverseFree (some .packFree)
private def requestPacketPackFree := requestPacketMove 34 37 (by decide) none [requestPacketBoundary] .packFree (some .packTarget)
private def requestPacketPackTarget := requestPacketMove 36 37 (by decide) none [requestPacketBoundary] .packTarget (some .packSource)
private def requestPacketPackSource := requestPacketMove 35 37 (by decide) none [] .packSource none

private def requestPacketProgram : RequestPacketLabel → RequestPacketCode
  | .frame state => StackIndexEmbedding.statement requestPacketFrameSlots
      (requestPacketFrameTag.returningStatement (.openRank false) (RequestPacketFrame.m state))
  | .openRank outward => (requestPacketOpenRank outward).code
  | .restoreRank outward => (requestPacketRestoreRank outward).code
  | .rank outward state => StackIndexEmbedding.statement requestPacketRankSlots
      ((requestPacketRankTag outward).returningStatement (.saveRank outward) (RequestPacketRank.m state))
  | .saveRank outward => (requestPacketSaveRank outward).code
  | .openFree => requestPacketOpenFree.code
  | .restoreFree => requestPacketRestoreFree.code
  | .free state => StackIndexEmbedding.statement requestPacketFreeSlots
      (requestPacketFreeTag.returningStatement .seedOutput (RequestPacketFree.m state))
  | .seedOutput => push 37 (fun _ => requestPacketBoundary) <| load (fun _ => requestPacketInitial) (goto fun _ => .reverseFree)
  | .reverseFree => requestPacketReverseFree.code
  | .packFree => requestPacketPackFree.code
  | .packTarget => requestPacketPackTarget.code
  | .packSource => requestPacketPackSource.code

/-- Compute both exact terminal ranks and the free keys, then write them in weighted trace order. -/
abbrev steinerUnaryForestRequestPacketMachine : FinTM2 where
  K := Fin 38
  k₀ := 0
  k₁ := 37
  Γ _ := SteinerForestRequestPacketSymbol
  Λ := RequestPacketLabel
  σ := RequestPacketRegister
  m := requestPacketProgram
  main := .frame RequestPacketFrame.main
  initialState := requestPacketInitial

private structure RequestPacketWords where
  raw : List SteinerForestRequestPacketSymbol := []
  freeOut : List SteinerForestRequestPacketSymbol := []
  unread : List SteinerForestRequestPacketSymbol := []
  rankOut : List SteinerForestRequestPacketSymbol := []
  rankIn : List SteinerForestRequestPacketSymbol := []
  freeIn : List SteinerForestRequestPacketSymbol := []
  scratch : List SteinerForestRequestPacketSymbol := []
  source : List SteinerForestRequestPacketSymbol := []
  target : List SteinerForestRequestPacketSymbol := []
  output : List SteinerForestRequestPacketSymbol := []

private def requestPacketTapes (words : RequestPacketWords) (slot : Fin 38) : List SteinerForestRequestPacketSymbol :=
  match slot.val with
  | 0 => words.raw
  | 6 => words.freeOut
  | 7 => words.unread
  | 12 => words.rankOut
  | 16 => words.rankIn
  | 30 => words.freeIn
  | 34 => words.scratch
  | 35 => words.source
  | 36 => words.target
  | 37 => words.output
  | _ => []

private def requestPacketCfg (label : Option RequestPacketLabel) (words : RequestPacketWords) :
    steinerUnaryForestRequestPacketMachine.Cfg := ⟨label,requestPacketInitial,requestPacketTapes words⟩

private abbrev RequestPacketRun (a b : steinerUnaryForestRequestPacketMachine.Cfg) (clock : ℕ) :=
  EvalsToInTime steinerUnaryForestRequestPacketMachine.step a (some b) clock

private def requestPacketOne {a b : steinerUnaryForestRequestPacketMachine.Cfg}
    (step : steinerUnaryForestRequestPacketMachine.step a = some b) : RequestPacketRun a b 1 :=
  ⟨⟨1,step⟩,le_rfl⟩

private def requestPacketThen {a b c : steinerUnaryForestRequestPacketMachine.Cfg} {x y : ℕ}
    (first : RequestPacketRun a b x) (next : RequestPacketRun b c y) : RequestPacketRun a c (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ first next

private def requestPacketWithin {a b : steinerUnaryForestRequestPacketMachine.Cfg} {x y : ℕ}
    (run : RequestPacketRun a b x) (fits : x ≤ y) : RequestPacketRun a b y := ⟨run.toEvalsTo,run.steps_le_m.trans fits⟩

private theorem requestPacketCfg_ext {a b : steinerUnaryForestRequestPacketMachine.Cfg}
    (label : a.l = b.l) (register : a.var = b.var) (tapes : ∀ port, a.stk port = b.stk port) : a = b := by
  cases a
  cases b
  congr
  exact funext tapes

private def requestPacketFullMove
    (part : StackPrefixMove (Fin 38) SteinerForestRequestPacketSymbol RequestPacketLabel RequestPacketRegister)
    (code : requestPacketProgram part.again = part.code) (plain : part.delimiter = none) (reset : part.initial = requestPacketInitial)
    (word : List SteinerForestRequestPacketSymbol) (before after : RequestPacketWords)
    (source : requestPacketTapes before part.source = word)
    (arranged : part.afterTapes word [] (requestPacketTapes before) = requestPacketTapes after) :
    RequestPacketRun (requestPacketCfg (some part.again) before) (requestPacketCfg part.after after) (word.length+1) := by
  have run := part.runAll (host := requestPacketProgram) code word (requestPacketTapes before) source plain
  rw [arranged,reset] at run
  exact run

private noncomputable def requestPacketFrameRun (h n : ℕ) (request : Fin n × Fin n) (flags : List Bool) :
    let raw := encodeSteinerUnaryForestRequestFrames h n request flags
    let output := steinerUnaryForestRequestFramesAnswer h n request flags
    RequestPacketRun (requestPacketCfg (some (.frame RequestPacketFrame.main)) {raw := raw.map steinerForestRequestPacketFrameSymbol})
      (requestPacketCfg (some (.openRank false)) {unread := output.map steinerForestRequestPacketFrameSymbol}) (9*raw.length) := by
  let raw := encodeSteinerUnaryForestRequestFrames h n request flags
  let output := steinerUnaryForestRequestFramesAnswer h n request flags
  let extra := requestPacketTapes {}
  have vacant (port : Fin 8) : extra (requestPacketFrameSlots port) = [] := by fin_cases port <;> rfl
  have first := StackIndexEmbedding.mountedReturn_mappedSingleton requestPacketFrameSlots requestPacketFrameTag (.openRank false)
    extra vacant (initList RequestPacketFrame raw) 0 raw (.frame RequestPacketFrame.main) requestPacketInitial rfl rfl (fun _ => rfl)
  have last := StackIndexEmbedding.mountedReturn_mappedSingleton requestPacketFrameSlots requestPacketFrameTag (.openRank false)
    extra vacant (haltList RequestPacketFrame output) 7 output (.openRank false) requestPacketInitial rfl rfl (fun _ => rfl)
  have run := StackIndexEmbedding.mountedReturn_run requestPacketFrameSlots requestPacketFrameTag (.openRank false) extra
    (base := RequestPacketFrame.m) (host := requestPacketProgram) (fun _ => rfl) (steinerUnaryForestRequestFramesMachine_run h n request flags)
  rw [first,last] at run
  have start : Function.update extra (requestPacketFrameSlots 0) (raw.map requestPacketFrameTag.writeSymbol) =
      requestPacketTapes {raw := raw.map steinerForestRequestPacketFrameSymbol} := by
    funext port
    fin_cases port <;> rfl
  have finish : Function.update extra (requestPacketFrameSlots 7) (output.map requestPacketFrameTag.writeSymbol) =
      requestPacketTapes {unread := output.map steinerForestRequestPacketFrameSymbol} := by
    funext port
    fin_cases port <;> rfl
  rw [start,finish] at run
  exact run

private def requestPacketLoadRank (outward : Bool) (input : List Bool) (remaining source target : List SteinerForestRequestPacketSymbol) :
    let rank := input.map requestPacketBit
    RequestPacketRun (requestPacketCfg (some (.openRank outward)) {unread := rank++requestPacketBoundary::remaining,source := source,target := target})
      (requestPacketCfg (some (.rank outward RequestPacketRank.main)) {unread := remaining,rankIn := rank,source := source,target := target})
      (2*input.length+2) := by
  let rank := input.map requestPacketBit
  let before : RequestPacketWords := {unread := rank++requestPacketBoundary::remaining,source := source,target := target}
  let moved : RequestPacketWords := {unread := remaining,scratch := rank.reverse,source := source,target := target}
  let after : RequestPacketWords := {unread := remaining,rankIn := rank,source := source,target := target}
  let stage := requestPacketOpenRank outward
  have allowed (value : SteinerForestRequestPacketSymbol) (present : value ∈ rank) : stage.accept (some value) = true := by
    obtain ⟨bit,_,rfl⟩ := List.mem_map.mp present
    cases bit <;> rfl
  have split := stage.run (host := requestPacketProgram) rfl rank (requestPacketBoundary::remaining) (requestPacketTapes before) rfl allowed rfl
  have arranged : stage.afterTapes rank (requestPacketBoundary::remaining) (requestPacketTapes before) = requestPacketTapes moved := by
    funext port
    fin_cases port <;> first | rfl | exact List.append_nil _
  rw [arranged] at split
  have restore := requestPacketFullMove (requestPacketRestoreRank outward) rfl rfl rfl rank.reverse moved after rfl (by
    funext port
    fin_cases port <;> first | rfl | exact (List.append_nil _).trans (List.reverse_reverse rank))
  have run := requestPacketThen split restore
  apply requestPacketWithin run
  simp only [List.length_reverse,rank,List.length_map]
  omega

private noncomputable def requestPacketRankClock (h : ℕ) : Polynomial ℕ := (steinerUnaryForestTerminalRankMachine_polytime h).time
private noncomputable def requestPacketFreeClock (h : ℕ) : Polynomial ℕ := (steinerUnaryForestRequestFreeMachine_polytime h).time

private noncomputable def requestPacketRankRun (h n : ℕ) (outward : Bool) (terminal : ℕ)
    (remaining source target : List SteinerForestRequestPacketSymbol) :
    let raw := encodeSteinerUnaryForestTerminalRank h n outward terminal
    let output := steinerUnaryForestTerminalRankAnswer h n outward terminal
    RequestPacketRun (requestPacketCfg (some (.rank outward RequestPacketRank.main))
        {unread := remaining,rankIn := raw.map requestPacketBit,source := source,target := target})
      (requestPacketCfg (some (.saveRank outward))
        {unread := remaining,rankOut := output.map requestPacketBit,source := source,target := target})
      ((requestPacketRankClock h).eval raw.length) := by
  let raw := encodeSteinerUnaryForestTerminalRank h n outward terminal
  let output := steinerUnaryForestTerminalRankAnswer h n outward terminal
  let extra := requestPacketTapes {unread := remaining,source := source,target := target}
  let tag := requestPacketRankTag outward
  have vacant (port : Fin 11) : extra (requestPacketRankSlots port) = [] := by fin_cases port <;> rfl
  have first := StackIndexEmbedding.mountedReturn_mappedSingleton requestPacketRankSlots tag (.saveRank outward)
    extra vacant (initList RequestPacketRank raw) 8 raw (.rank outward RequestPacketRank.main) requestPacketInitial rfl rfl (fun _ => rfl)
  have last := StackIndexEmbedding.mountedReturn_mappedSingleton requestPacketRankSlots tag (.saveRank outward)
    extra vacant (haltList RequestPacketRank output) 4 output (.saveRank outward) requestPacketInitial rfl rfl (fun _ => rfl)
  have stage : TM2OutputsInTime RequestPacketRank raw (some output) ((requestPacketRankClock h).eval raw.length) := by
    simpa only [steinerUnaryForestTerminalRankMachine_polytime,Equiv.refl,id_eq,List.map_id_fun,requestPacketRankClock] using
      (steinerUnaryForestTerminalRankMachine_polytime h).outputsFun (n,outward,terminal)
  have run := StackIndexEmbedding.mountedReturn_run requestPacketRankSlots tag (.saveRank outward) extra
    (base := RequestPacketRank.m) (host := requestPacketProgram) (fun _ => rfl) stage
  rw [first,last] at run
  have start : Function.update extra (requestPacketRankSlots 8) (raw.map tag.writeSymbol) =
      requestPacketTapes {unread := remaining,rankIn := raw.map requestPacketBit,source := source,target := target} := by
    funext port
    fin_cases port <;> rfl
  have finish : Function.update extra (requestPacketRankSlots 4) (output.map tag.writeSymbol) =
      requestPacketTapes {unread := remaining,rankOut := output.map requestPacketBit,source := source,target := target} := by
    funext port
    fin_cases port <;> rfl
  rw [start,finish] at run
  exact run

private def requestPacketArchiveRank (outward : Bool) (remaining source rank : List SteinerForestRequestPacketSymbol) :
    let before : RequestPacketWords := {unread := remaining,rankOut := rank,source := if outward then source else []}
    let after : RequestPacketWords :=
      if outward then {unread := remaining,source := source,target := rank.reverse} else {unread := remaining,source := rank.reverse}
    RequestPacketRun (requestPacketCfg (some (.saveRank outward)) before) (requestPacketCfg (some (requestPacketAfterRank outward)) after)
      (rank.length+1) := by
  let part := requestPacketSaveRank outward
  apply requestPacketFullMove part rfl rfl rfl rank _ _ rfl
  cases outward <;> funext port <;> fin_cases port <;> first | rfl | exact List.append_nil _

private def requestPacketLoadFree (input source target : List SteinerForestRequestPacketSymbol) :
    RequestPacketRun (requestPacketCfg (some .openFree) {unread := input,source := source,target := target})
      (requestPacketCfg (some (.free RequestPacketFree.main)) {freeIn := input,source := source,target := target}) (2*input.length+2) := by
  let before : RequestPacketWords := {unread := input,source := source,target := target}
  let moved : RequestPacketWords := {scratch := input.reverse,source := source,target := target}
  let after : RequestPacketWords := {freeIn := input,source := source,target := target}
  have move := requestPacketFullMove requestPacketOpenFree rfl rfl rfl input before moved rfl (by
    funext port
    fin_cases port <;> first | rfl | exact List.append_nil _)
  have restore := requestPacketFullMove requestPacketRestoreFree rfl rfl rfl input.reverse moved after rfl (by
    funext port
    fin_cases port <;> first | rfl | exact (List.append_nil _).trans (List.reverse_reverse input))
  apply requestPacketWithin (requestPacketThen move restore)
  simp only [List.length_reverse]
  omega

private noncomputable def requestPacketFreeRun {n : ℕ} (G : Arcs (Fin n)) (h : ℕ) (request : Fin n × Fin n)
    (source target : List SteinerForestRequestPacketSymbol) :
    let raw := encodeSteinerUnaryForestRequestFree G h request
    let output := steinerUnaryForestRequestFreeAnswer G h request
    RequestPacketRun (requestPacketCfg (some (.free RequestPacketFree.main))
        {freeIn := raw.map steinerForestRequestPacketFrameSymbol,source := source,target := target})
      (requestPacketCfg (some .seedOutput) {freeOut := output.map steinerForestRequestPacketFrameSymbol,source := source,target := target})
      ((requestPacketFreeClock h).eval raw.length) := by
  let raw := encodeSteinerUnaryForestRequestFree G h request
  let output := steinerUnaryForestRequestFreeAnswer G h request
  let extra := requestPacketTapes {source := source,target := target}
  have vacant (port : Fin 34) : extra (requestPacketFreeSlots port) = [] := by fin_cases port <;> rfl
  have first := StackIndexEmbedding.mountedReturn_mappedSingleton requestPacketFreeSlots requestPacketFreeTag .seedOutput
    extra vacant (initList RequestPacketFree raw) 30 raw (.free RequestPacketFree.main) requestPacketInitial rfl rfl (fun _ => rfl)
  have last := StackIndexEmbedding.mountedReturn_mappedSingleton requestPacketFreeSlots requestPacketFreeTag .seedOutput
    extra vacant (haltList RequestPacketFree output) 6 output .seedOutput requestPacketInitial rfl rfl (fun _ => rfl)
  have stage : TM2OutputsInTime RequestPacketFree raw (some output) ((requestPacketFreeClock h).eval raw.length) := by
    simpa only [steinerUnaryForestRequestFreeMachine_polytime,Equiv.refl,id_eq,List.map_id_fun,requestPacketFreeClock] using
      (steinerUnaryForestRequestFreeMachine_polytime h).outputsFun ⟨n,G,request⟩
  have run := StackIndexEmbedding.mountedReturn_run requestPacketFreeSlots requestPacketFreeTag .seedOutput extra
    (base := RequestPacketFree.m) (host := requestPacketProgram) (fun _ => rfl) stage
  rw [first,last] at run
  have start : Function.update extra (requestPacketFreeSlots 30) (raw.map requestPacketFreeTag.writeSymbol) =
      requestPacketTapes {freeIn := raw.map steinerForestRequestPacketFrameSymbol,source := source,target := target} := by
    funext port
    fin_cases port <;> rfl
  have finish : Function.update extra (requestPacketFreeSlots 6) (output.map requestPacketFreeTag.writeSymbol) =
      requestPacketTapes {freeOut := output.map steinerForestRequestPacketFrameSymbol,source := source,target := target} := by
    funext port
    fin_cases port <;> rfl
  rw [start,finish] at run
  exact run

private def requestPacketPack (source target free : List SteinerForestRequestPacketSymbol) :
    let D := requestPacketBoundary
    RequestPacketRun (requestPacketCfg (some .seedOutput) {source := source.reverse,target := target.reverse,freeOut := free})
      (requestPacketCfg none {output := source++D::(target++D::(free++[D]))}) (2*free.length+source.length+target.length+5) := by
  let D := requestPacketBoundary
  let raw : RequestPacketWords := {source := source.reverse,target := target.reverse,freeOut := free}
  let seeded : RequestPacketWords := {raw with output := [D]}
  let reversed : RequestPacketWords := {seeded with freeOut := [],scratch := free.reverse}
  let packed : RequestPacketWords := {reversed with scratch := [],output := D::(free++[D])}
  let withTarget : RequestPacketWords := {packed with target := [],output := D::(target++D::(free++[D]))}
  let final : RequestPacketWords := {output := source++D::(target++D::(free++[D]))}
  have seed : RequestPacketRun (requestPacketCfg (some .seedOutput) raw) (requestPacketCfg (some .reverseFree) seeded) 1 := by
    apply requestPacketOne
    apply congrArg some
    apply requestPacketCfg_ext <;> first | rfl | (intro port; fin_cases port <;> rfl)
  have reverse := requestPacketFullMove requestPacketReverseFree rfl rfl rfl free seeded reversed rfl (by
    funext port
    fin_cases port <;> first | rfl | exact List.append_nil _)
  have pack := requestPacketFullMove requestPacketPackFree rfl rfl rfl free.reverse reversed packed rfl (by
    funext port
    fin_cases port <;> first | rfl | exact congrArg (fun word => D::(word++[D])) (List.reverse_reverse free))
  have joinTarget := requestPacketFullMove requestPacketPackTarget rfl rfl rfl target.reverse packed withTarget rfl (by
    funext port
    fin_cases port <;> first | rfl | exact congrArg (fun word => D::(word++D::(free++[D]))) (List.reverse_reverse target))
  have joinSource := requestPacketFullMove requestPacketPackSource rfl rfl rfl source.reverse withTarget final rfl (by
    funext port
    fin_cases port <;> first | rfl | exact congrArg (fun word => word++D::(target++D::(free++[D]))) (List.reverse_reverse source))
  have run := requestPacketThen (requestPacketThen (requestPacketThen (requestPacketThen seed reverse) pack) joinTarget) joinSource
  apply requestPacketWithin run
  simp only [List.length_reverse]
  omega

private theorem requestPacketFrames_words {n : ℕ} (G : Arcs (Fin n)) (h : ℕ) (request : Fin n × Fin n) :
    let flags := steinerForestZeroPriceFlags (steinerForestOrderedCopiedWeights G h)
    (steinerUnaryForestRequestFramesAnswer h n request flags).map steinerForestRequestPacketFrameSymbol =
      (encodeSteinerUnaryForestTerminalRank h n false request.1.val).map requestPacketBit++requestPacketBoundary::
        ((encodeSteinerUnaryForestTerminalRank h n true request.2.val).map requestPacketBit++requestPacketBoundary::
          (encodeSteinerUnaryForestRequestFree G h request).map steinerForestRequestPacketFrameSymbol) := by
  simp only [steinerUnaryForestRequestFramesAnswer,List.map_append,List.map_cons,List.map_map]
  rfl

private theorem requestPacketAnswer_words {n : ℕ} (G : Arcs (Fin n)) (h : ℕ) (request : Fin n × Fin n) :
    steinerUnaryForestRequestPacketAnswer G h request =
      (steinerUnaryForestTerminalRankAnswer h n false request.1.val).map requestPacketBit++requestPacketBoundary::
        ((steinerUnaryForestTerminalRankAnswer h n true request.2.val).map requestPacketBit++requestPacketBoundary::
          ((steinerUnaryForestRequestFreeAnswer G h request).map steinerForestRequestPacketFrameSymbol++[requestPacketBoundary])) := by
  rw [steinerUnaryForestTerminalRankAnswer_source G h request,steinerUnaryForestTerminalRankAnswer_sink G h request]
  simp only [steinerUnaryForestRequestPacketAnswer,encodeSteinerUnaryWeightedSharedTraceRequest,
    steinerUnaryForestRequestFreeAnswer,List.map_append,List.map_cons,List.map_nil,List.map_map,List.map_replicate,
    List.append_assoc,List.cons_append]
  rfl

private theorem requestPacketInputSize {n : ℕ} (G : Arcs (Fin n)) (h : ℕ) (request : Fin n × Fin n) :
    (encodeSteinerUnaryForestTerminalRank h n false request.1.val).length+
      (encodeSteinerUnaryForestTerminalRank h n true request.2.val).length+(encodeSteinerUnaryForestRequestFree G h request).length ≤
      7*(encodeSteinerUnaryForestRequestPacket G h request).length := by
  let flags := steinerForestZeroPriceFlags (steinerForestOrderedCopiedWeights G h)
  have fits := steinerUnaryForestRequestFramesAnswer_length_le h n request flags
  have length := congrArg List.length (requestPacketFrames_words G h request)
  simp only [List.length_map,List.length_append,List.length_cons] at length
  change (steinerUnaryForestRequestFramesAnswer h n request flags).length = _ at length
  unfold encodeSteinerUnaryForestRequestPacket encodeSteinerUnaryForestRequestPacketFields
  simp only [List.length_map]
  change _ ≤ 7*(encodeSteinerUnaryForestRequestFrames h n request flags).length
  omega

private def requestPacketRankBound (h X : ℕ) : ℕ := (4*X+1)*(X+1)^h
private def requestPacketFreeBound (X : ℕ) : ℕ := X^2+4*X+3

private theorem requestPacketRankBound_mono (h : ℕ) : Monotone (requestPacketRankBound h) := by
  intro a b order
  unfold requestPacketRankBound
  gcongr

private theorem requestPacketFreeBound_mono : Monotone requestPacketFreeBound := by
  intro a b order
  unfold requestPacketFreeBound
  gcongr

private theorem requestPacketPoly_mono (clock : Polynomial ℕ) : Monotone clock.eval := by
  intro a b order
  change clock.eval a ≤ clock.eval b
  rw [Polynomial.eval_eq_sum_range,Polynomial.eval_eq_sum_range]
  exact Finset.sum_le_sum (fun _ _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left order _))

private theorem requestPacketOutputParts {n : ℕ} (G : Arcs (Fin n)) (h : ℕ) (request : Fin n × Fin n) :
    let X := (encodeSteinerUnaryForestRequestPacket G h request).length
    (steinerUnaryForestTerminalRankAnswer h n false request.1.val).length ≤ requestPacketRankBound h (7*X) ∧
      (steinerUnaryForestTerminalRankAnswer h n true request.2.val).length ≤ requestPacketRankBound h (7*X) ∧
      (steinerUnaryForestRequestFreeAnswer G h request).length ≤ requestPacketFreeBound (7*X) := by
  let X := (encodeSteinerUnaryForestRequestPacket G h request).length
  have size := requestPacketInputSize G h request
  change _ ≤ 7*X at size
  have inSource : (encodeSteinerUnaryForestTerminalRank h n false request.1.val).length ≤ 7*X := by omega
  have inTarget : (encodeSteinerUnaryForestTerminalRank h n true request.2.val).length ≤ 7*X := by omega
  have inFree : (encodeSteinerUnaryForestRequestFree G h request).length ≤ 7*X := by omega
  exact ⟨(steinerUnaryForestTerminalRankAnswer_length_le h n false request.1.val).trans (requestPacketRankBound_mono h inSource),
    (steinerUnaryForestTerminalRankAnswer_length_le h n true request.2.val).trans (requestPacketRankBound_mono h inTarget),
    (steinerUnaryForestRequestFreeAnswer_length_le G h request).trans (requestPacketFreeBound_mono inFree)⟩

/-- The exact weighted request word has polynomial length in the original fields at fixed height. -/
theorem steinerUnaryForestRequestPacketAnswer_length_le {n : ℕ} (G : Arcs (Fin n)) (h : ℕ) (request : Fin n × Fin n) :
    let Y := 7*(encodeSteinerUnaryForestRequestPacket G h request).length
    (steinerUnaryForestRequestPacketAnswer G h request).length ≤ 2*((4*Y+1)*(Y+1)^h)+Y^2+4*Y+6 := by
  obtain ⟨source,target,free⟩ := requestPacketOutputParts G h request
  rw [requestPacketAnswer_words]
  simp only [List.length_map,List.length_append,List.length_cons,List.length_nil]
  unfold requestPacketRankBound at source target
  unfold requestPacketFreeBound at free
  omega

/-- Framing, opening and writing the fields plus polynomial bounds for the two ranks and free-row computation. -/
noncomputable def steinerUnaryForestRequestPacketClock (h : ℕ) : Polynomial ℕ :=
  let X : Polynomial ℕ := Polynomial.X
  let Y := Polynomial.C 7*X
  let rank := (Polynomial.C 4*Y+Polynomial.C 1)*(Y+Polynomial.C 1)^h
  let free := Y^2+Polynomial.C 4*Y+Polynomial.C 3
  Polynomial.C 2*(requestPacketRankClock h).comp Y+(requestPacketFreeClock h).comp Y+
    Polynomial.C 23*X+Polynomial.C 4*rank+Polynomial.C 2*free+Polynomial.C 13

private theorem requestPacketClock_eval (h X : ℕ) :
    (steinerUnaryForestRequestPacketClock h).eval X =
      2*(requestPacketRankClock h).eval (7*X)+(requestPacketFreeClock h).eval (7*X)+
        23*X+4*requestPacketRankBound h (7*X)+2*requestPacketFreeBound (7*X)+13 := by
  simp only [steinerUnaryForestRequestPacketClock,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_comp,
    Polynomial.eval_C,Polynomial.eval_X,Polynomial.eval_pow,requestPacketRankBound,requestPacketFreeBound]

/-- The explicit transition bound of the full weighted request constructor. -/
def steinerUnaryForestRequestPacketTime (h X : ℕ) : ℕ :=
  let Y := 7*X
  2*steinerUnaryForestTerminalRankTime h Y+steinerUnaryForestRequestFreeTime h Y+23*X+
    4*requestPacketRankBound h Y+2*requestPacketFreeBound Y+13

/-- Evaluating the transition polynomial gives the executable numerical clock. -/
theorem steinerUnaryForestRequestPacketClock_eval (h X : ℕ) :
    (steinerUnaryForestRequestPacketClock h).eval X = steinerUnaryForestRequestPacketTime h X := by
  rw [requestPacketClock_eval]
  simp only [steinerUnaryForestRequestPacketTime,requestPacketRankClock,requestPacketFreeClock,
    steinerUnaryForestTerminalRankMachine_polytime,steinerUnaryForestRequestFreeMachine_polytime,
    steinerUnaryForestAttachmentColumnMachine_polytime,steinerUnaryForestPriceFramesMachine_polytime,
    Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_comp,Polynomial.eval_C,Polynomial.eval_X,
    steinerUnaryHistoryCountTime_eval,steinerUnaryForestAttachmentRowsTime_eval,steinerUnaryForestPriceInputTime_eval,
    steinerUnaryForestTerminalRankTime,steinerUnaryForestRequestFreeTime,steinerUnaryForestAttachmentColumnTime,
    steinerUnaryForestPriceInputSizeBound,steinerUnaryForestPriceFramesTime]

/-- The native machine produces the complete typed weighted request from one original request and the shared flags. -/
noncomputable def steinerUnaryForestRequestPacketMachine_run {n : ℕ} (G : Arcs (Fin n)) (h : ℕ) (request : Fin n × Fin n) :
    let raw := encodeSteinerUnaryForestRequestPacket G h request
    TM2OutputsInTime steinerUnaryForestRequestPacketMachine raw (some (steinerUnaryForestRequestPacketAnswer G h request))
      ((steinerUnaryForestRequestPacketClock h).eval raw.length) := by
  let raw := encodeSteinerUnaryForestRequestPacket G h request
  let answer := steinerUnaryForestRequestPacketAnswer G h request
  let flags := steinerForestZeroPriceFlags (steinerForestOrderedCopiedWeights G h)
  let a := encodeSteinerUnaryForestTerminalRank h n false request.1.val
  let b := encodeSteinerUnaryForestTerminalRank h n true request.2.val
  let c := encodeSteinerUnaryForestRequestFree G h request
  let source := (steinerUnaryForestTerminalRankAnswer h n false request.1.val).map requestPacketBit
  let target := (steinerUnaryForestTerminalRankAnswer h n true request.2.val).map requestPacketBit
  let free := (steinerUnaryForestRequestFreeAnswer G h request).map steinerForestRequestPacketFrameSymbol
  let rawFree := c.map steinerForestRequestPacketFrameSymbol
  let tail := b.map requestPacketBit++requestPacketBoundary::rawFree
  let framed := steinerUnaryForestRequestFramesAnswer h n request flags
  have frame := requestPacketFrameRun h n request flags
  change RequestPacketRun (requestPacketCfg (some (.frame RequestPacketFrame.main)) {raw := raw})
    (requestPacketCfg (some (.openRank false)) {unread := framed.map steinerForestRequestPacketFrameSymbol}) _ at frame
  have prepared : framed.map steinerForestRequestPacketFrameSymbol = a.map requestPacketBit++requestPacketBoundary::tail :=
    requestPacketFrames_words G h request
  rw [prepared] at frame
  have openSource := requestPacketLoadRank false a tail [] []
  have computeSource := requestPacketRankRun h n false request.1.val tail [] []
  have saveSource := requestPacketArchiveRank false tail [] source
  have left := requestPacketThen (requestPacketThen openSource computeSource) saveSource
  have openTarget := requestPacketLoadRank true b rawFree source.reverse []
  have computeTarget := requestPacketRankRun h n true request.2.val rawFree source.reverse []
  have saveTarget := requestPacketArchiveRank true rawFree source.reverse target
  have right := requestPacketThen (requestPacketThen openTarget computeTarget) saveTarget
  have openFree := requestPacketLoadFree rawFree source.reverse target.reverse
  have computeFree := requestPacketFreeRun G h request source.reverse target.reverse
  have selectFree := requestPacketThen openFree computeFree
  have pack := requestPacketPack source target free
  change RequestPacketRun _ (requestPacketCfg none {output := source++requestPacketBoundary::
    (target++requestPacketBoundary::(free++[requestPacketBoundary]))}) _ at pack
  have exactAnswer : answer = source++requestPacketBoundary::(target++requestPacketBoundary::(free++[requestPacketBoundary])) :=
    requestPacketAnswer_words G h request
  rw [← exactAnswer] at pack
  have run := requestPacketThen (requestPacketThen (requestPacketThen (requestPacketThen frame left) right) selectFree) pack
  have start : initList steinerUnaryForestRequestPacketMachine raw =
      requestPacketCfg (some (.frame RequestPacketFrame.main)) {raw := raw} := by
    apply requestPacketCfg_ext <;> first | rfl | (intro port; fin_cases port <;> rfl)
  have finish : haltList steinerUnaryForestRequestPacketMachine answer = requestPacketCfg none {output := answer} := by
    apply requestPacketCfg_ext <;> first | rfl | (intro port; fin_cases port <;> rfl)
  rw [← start,← finish] at run
  refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
  let X := raw.length
  have rawLength : (encodeSteinerUnaryForestRequestFrames h n request flags).length = X := (List.length_map ..).symm
  have size := requestPacketInputSize G h request
  change a.length+b.length+c.length ≤ 7*X at size
  have leftWork : (requestPacketRankClock h).eval a.length ≤ (requestPacketRankClock h).eval (7*X) :=
    requestPacketPoly_mono (requestPacketRankClock h) (by omega)
  have rightWork : (requestPacketRankClock h).eval b.length ≤ (requestPacketRankClock h).eval (7*X) :=
    requestPacketPoly_mono (requestPacketRankClock h) (by omega)
  have freeWork : (requestPacketFreeClock h).eval c.length ≤ (requestPacketFreeClock h).eval (7*X) :=
    requestPacketPoly_mono (requestPacketFreeClock h) (by omega)
  obtain ⟨sourceSize,targetSize,freeSize⟩ := requestPacketOutputParts G h request
  have sourceFits : source.length ≤ requestPacketRankBound h (7*X) := by simpa only [source,List.length_map] using sourceSize
  have targetFits : target.length ≤ requestPacketRankBound h (7*X) := by simpa only [target,List.length_map] using targetSize
  have freeFits : free.length ≤ requestPacketFreeBound (7*X) := by simpa only [free,List.length_map] using freeSize
  have freeInputSize : rawFree.length = c.length := List.length_map ..
  change 9*(encodeSteinerUnaryForestRequestFrames h n request flags).length+
    (2*a.length+2+(requestPacketRankClock h).eval a.length+(source.length+1))+
    (2*b.length+2+(requestPacketRankClock h).eval b.length+(target.length+1))+
    (2*rawFree.length+2+(requestPacketFreeClock h).eval c.length)+
    (2*free.length+source.length+target.length+5) ≤ (steinerUnaryForestRequestPacketClock h).eval X
  rw [rawLength,freeInputSize,requestPacketClock_eval]
  omega

/-- One original request has a native polynomial for its complete weighted input at fixed height. -/
noncomputable def steinerUnaryForestRequestPacketMachine_polytime (h : ℕ) :
    TM2ComputableInPolyTime
      (fun input : Σ n : ℕ, Arcs (Fin n) × (Fin n × Fin n) => encodeSteinerUnaryForestRequestPacket input.2.1 h input.2.2)
      id (fun input => steinerUnaryForestRequestPacketAnswer input.2.1 h input.2.2) where
  tm := steinerUnaryForestRequestPacketMachine
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time := steinerUnaryForestRequestPacketClock h
  outputsFun input := by
    simpa only [Equiv.refl,id_eq,List.map_id_fun] using steinerUnaryForestRequestPacketMachine_run input.2.1 h input.2.2

end OnlineReachabilityPreservers
