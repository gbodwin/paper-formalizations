import OnlineReachabilityPreservers.SteinerStackMountedReturn
import OnlineReachabilityPreservers.SteinerUnaryForestOriginalRankedDrawMachine

/-! Execute one original rounding tier and retain the rest of the sampled tape. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

abbrev SteinerForestOriginalRankedTierSymbol := Unit ⊕ (SteinerForestRankedTierFrameSymbol ⊕ (SteinerSeedLowCellLookupSymbol ⊕ Unit))
private abbrev OriginalTierSymbol := SteinerForestOriginalRankedTierSymbol
private def originalTierBoundary : OriginalTierSymbol := Sum.inl ()
private def originalTierWire (token : SteinerForestRankedTierFrameSymbol) : OriginalTierSymbol := Sum.inr (Sum.inl token)
private def originalTierJoinedWire (token : SteinerForestRankedDrawJoinSymbol) : OriginalTierSymbol := originalTierWire (Sum.inr (Sum.inr token))

private def originalTierDrawWire : SteinerForestOriginalRankedDrawSymbol → OriginalTierSymbol
  | .inl joined => originalTierJoinedWire joined
  | .inr token => Sum.inr (Sum.inr token)

private def originalTierReadDraw : OriginalTierSymbol → Option SteinerForestOriginalRankedDrawSymbol
  | .inr (.inl (.inr (.inr joined))) => some (.inl joined)
  | .inr (.inr token) => some (.inr token)
  | _ => none

private def originalTierReadFrame : OriginalTierSymbol → Option SteinerForestRankedTierFrameSymbol
  | .inr (.inl token) => some token
  | _ => none

private def originalTierOldTally : OriginalTierSymbol := originalTierJoinedWire (Sum.inr (Sum.inl (Sum.inr (some true))))
private def originalTierOldBoundary : OriginalTierSymbol := originalTierDrawWire (Sum.inr (Sum.inl (Sum.inl ())))
private def originalTierNewTally : OriginalTierSymbol :=
  originalTierWire (Sum.inr (Sum.inl (Sum.inr (steinerOriginalRankedHistoryWire (Sum.inr (some true))))))
private def originalTierFrameBoundary : OriginalTierSymbol := originalTierWire (Sum.inl ())

private def originalTierTape {n : ℕ} (h : ℕ) (graph arrivals : List (Fin n × Fin n)) : List OriginalTierSymbol :=
  (encodeSteinerUnaryForestOriginalCapacities h graph arrivals).map
    (fun entry => originalTierWire (Sum.inr (Sum.inl (Sum.inr (Sum.inr entry)))))++[originalTierFrameBoundary]

/-- The original graph and arrivals supply the worker trace, while the original fair tape supplies the draws. -/
def encodeSteinerUnaryForestOriginalRankedTier (h : ℕ) {n : ℕ} (graph arrivals : List (Fin n × Fin n)) (tape : List Bool)
    (coords : SteinerForestSeedLegCoordinates) : List SteinerForestOriginalRankedTierSymbol :=
  originalTierTape h graph arrivals++originalTierBoundary::(encodeSteinerUnaryForestOriginalRankedDraw graph tape coords).map originalTierDrawWire

private def originalTierWidth (h : ℕ) {n : ℕ} (graph : List (Fin n × Fin n)) : ℕ := (forestScale graph.toFinset h).log2+1

/-- A successful original tier returns its verdict, capacity code and suffix. Both exhaustion replies pass through. -/
def steinerUnaryForestOriginalRankedTierAnswer (h : ℕ) {n : ℕ} (graph arrivals : List (Fin n × Fin n))
    (coords : SteinerForestSeedLegCoordinates) : SteinerForestOriginalRankedDrawReply → List SteinerForestOriginalRankedTierSymbol
  | .words packet => (steinerUnaryForestRankedTierJoinedAnswer h graph arrivals (originalTierWidth h graph) coords.tier packet).map originalTierWire
  | .sampleShort => (steinerUnaryForestOriginalRankedDrawAnswer h graph coords .sampleShort).map originalTierDrawWire
  | .decodeShort unread => (steinerUnaryForestOriginalRankedDrawAnswer h graph coords (.decodeShort unread)).map originalTierDrawWire

private abbrev OriginalTierDraw (h : ℕ) := steinerUnaryForestOriginalRankedDrawMachine h
private abbrev OriginalTierSolver := steinerUnaryForestRankedTierJoinedMachine
private abbrev OriginalTierDrawLabel := (OriginalTierDraw 0).Λ
private abbrev OriginalTierDrawRegister := (OriginalTierDraw 0).σ
private instance : Fintype OriginalTierDrawLabel := (OriginalTierDraw 0).ΛFin
private instance : Fintype OriginalTierDrawRegister := (OriginalTierDraw 0).σFin
private instance : Fintype OriginalTierSolver.Λ := OriginalTierSolver.ΛFin
private instance : Fintype OriginalTierSolver.σ := OriginalTierSolver.σFin

private inductive OriginalTierMove where
  | saveTrace | feedTrace | feedTier | feedWidth
  deriving DecidableEq

private instance : Fintype OriginalTierMove where
  elems := {.saveTrace,.feedTrace,.feedTier,.feedWidth}
  complete part := by cases part <;> decide

private inductive OriginalTierLabel where
  | move (part : OriginalTierMove) | draw (label : OriginalTierDrawLabel) | solve (label : OriginalTierSolver.Λ)
  | inspect | scan (width : Bool) | discard | finish
  deriving Fintype

private abbrev OriginalTierRegister := Option OriginalTierSymbol × OriginalTierDrawRegister × OriginalTierSolver.σ
private abbrev OriginalTierCode := StackMachineTag.Program (Fin 88) OriginalTierSymbol OriginalTierLabel OriginalTierRegister

private def originalTierRegister (seen : Option OriginalTierSymbol) : OriginalTierRegister :=
  (seen,(OriginalTierDraw 0).initialState,OriginalTierSolver.initialState)
private def originalTierInitial := originalTierRegister none

private def originalTierDrawLabel : OriginalTierLabel := .draw (OriginalTierDraw 0).main
private def originalTierSolverLabel : OriginalTierLabel := .solve OriginalTierSolver.main
private def originalTierDrawSlots : Fin 39 ↪ Fin 88 := Fin.castLEEmb (by decide)
private def originalTierSolverSlots : Fin 85 ↪ Fin 88 := Fin.castLEEmb (by decide)

private def originalTierDrawTag : StackMachineTag SteinerForestOriginalRankedDrawSymbol OriginalTierSymbol OriginalTierDrawLabel
    OriginalTierLabel OriginalTierDrawRegister OriginalTierRegister where
  writeSymbol := originalTierDrawWire
  readSymbol := originalTierReadDraw
  writeRegister r := (none,r,OriginalTierSolver.initialState)
  readRegister r := r.2.1
  writeLabel := .draw
  read_written_symbol token := by cases token <;> rfl
  read_written_register _ := rfl

private def originalTierSolverTag : StackMachineTag SteinerForestRankedTierFrameSymbol OriginalTierSymbol OriginalTierSolver.Λ
    OriginalTierLabel OriginalTierSolver.σ OriginalTierRegister where
  writeSymbol := originalTierWire
  readSymbol := originalTierReadFrame
  writeRegister r := (none,(OriginalTierDraw 0).initialState,r)
  readRegister r := r.2.2
  writeLabel := .solve
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def originalTierTransfer (source destination : Fin 88) (apart : source ≠ destination) (delimiter : Option OriginalTierSymbol)
    (part : OriginalTierMove) (after : OriginalTierLabel) : StackPrefixMove (Fin 88) OriginalTierSymbol OriginalTierLabel OriginalTierRegister where
  source := source
  destination := destination
  apart := apart
  delimiter := delimiter
  insert := []
  again := .move part
  after := some after
  initial := originalTierInitial
  record := originalTierRegister
  read := Prod.fst
  read_record _ := rfl

private def originalTierMove : OriginalTierMove → StackPrefixMove (Fin 88) OriginalTierSymbol OriginalTierLabel OriginalTierRegister
  | .saveTrace => originalTierTransfer 32 85 (by decide) (some originalTierBoundary) .saveTrace originalTierDrawLabel
  | .feedTrace => originalTierTransfer 85 0 (by decide) none .feedTrace (.move .feedTier)
  | .feedTier => originalTierTransfer 87 0 (by decide) none .feedTier (.move .feedWidth)
  | .feedWidth => originalTierTransfer 86 0 (by decide) none .feedWidth originalTierSolverLabel

private def originalTierNext (label : OriginalTierLabel) : OriginalTierCode := load (fun _ => originalTierInitial) (goto fun _ => label)
private def originalTierFieldPort (width : Bool) : Fin 88 := if width then 86 else 87
private def originalTierScanNext (width : Bool) : OriginalTierLabel := if width then .scan false else .move .feedTrace

private def originalTierProgram (h : ℕ) : OriginalTierLabel → OriginalTierCode
  | .move part => (originalTierMove part).code
  | .draw label => StackIndexEmbedding.statement originalTierDrawSlots
    (originalTierDrawTag.returningStatement .inspect ((OriginalTierDraw h).m label))
  | .solve label => StackIndexEmbedding.statement originalTierSolverSlots
    (originalTierSolverTag.returningStatement .finish (OriginalTierSolver.m label))
  | .inspect => pop 0 (fun _ => originalTierRegister) <| push 0 (fun r => r.1.getD originalTierBoundary) <|
    branch (fun r => decide (r.1 = some originalTierOldTally)) (originalTierNext (.scan true)) (originalTierNext .discard)
  | .scan width => pop 0 (fun _ => originalTierRegister) <|
    branch (fun r => decide (r.1 = some originalTierOldTally))
      (push (originalTierFieldPort width) (fun _ => originalTierNewTally) (originalTierNext (.scan width)))
      (push (originalTierFieldPort width) (fun _ => originalTierFrameBoundary) (originalTierNext (originalTierScanNext width)))
  | .discard => pop 85 (fun _ => originalTierRegister) <|
    branch (fun r => r.1.isSome) (originalTierNext .discard) (load (fun _ => originalTierInitial) halt)
  | .finish => halt

/-- Run the original draw program and feed the successful reply to the ranked tier worker on the original arrivals. -/
abbrev steinerUnaryForestOriginalRankedTierMachine (h : ℕ) : FinTM2 where
  K := Fin 88
  k₀ := 32
  k₁ := 0
  Γ _ := OriginalTierSymbol
  Λ := OriginalTierLabel
  σ := OriginalTierRegister
  m := originalTierProgram h
  main := .move .saveTrace
  initialState := originalTierInitial

private def originalTierTapes (fields : List (Fin 88 × List OriginalTierSymbol)) : Fin 88 → List OriginalTierSymbol :=
  fields.foldr (fun (slot,word) rest => Function.update rest slot word) (fun _ => [])

private def originalTierCfg (h : ℕ) (label : Option OriginalTierLabel) (fields : List (Fin 88 × List OriginalTierSymbol)) :
    (steinerUnaryForestOriginalRankedTierMachine h).Cfg := ⟨label,originalTierInitial,originalTierTapes fields⟩

private abbrev OriginalTierRun {h : ℕ} (first last : (steinerUnaryForestOriginalRankedTierMachine h).Cfg) (steps : ℕ) :=
  EvalsToInTime (steinerUnaryForestOriginalRankedTierMachine h).step first (some last) steps

private def originalTierThen {h : ℕ} {a b c : (steinerUnaryForestOriginalRankedTierMachine h).Cfg} {x y : ℕ}
    (first : OriginalTierRun (h := h) a b x) (last : OriginalTierRun (h := h) b c y) : OriginalTierRun (h := h) a c (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ first last

private def originalTierMoveAll (h : ℕ) (phase : OriginalTierMove) (word : List OriginalTierSymbol)
    (before after : List (Fin 88 × List OriginalTierSymbol)) (delimiter : (originalTierMove phase).delimiter = none)
    (input : originalTierTapes before (originalTierMove phase).source = word)
    (shape : (originalTierMove phase).afterTapes word [] (originalTierTapes before) = originalTierTapes after) :
    OriginalTierRun (h := h) (originalTierCfg h (some (.move phase)) before) (originalTierCfg h (originalTierMove phase).after after) (word.length+1) := by
  let part := originalTierMove phase
  have label : part.again = .move phase := by cases phase <;> rfl
  have initial : part.initial = originalTierInitial := by cases phase <;> rfl
  have on : originalTierProgram h part.again = part.code := by rw [label]; rfl
  have run := part.runAll (host := originalTierProgram h) on word (originalTierTapes before) input delimiter
  rw [label,initial,show part.afterTapes _ _ _ = _ from shape] at run
  exact run

private def originalTierPrepare (h : ℕ) {n : ℕ} (graph arrivals : List (Fin n × Fin n)) (tape : List Bool) (coords : SteinerForestSeedLegCoordinates) :
    let trace := originalTierTape h graph arrivals
    let draw := (encodeSteinerUnaryForestOriginalRankedDraw graph tape coords).map originalTierDrawWire
    OriginalTierRun (h := h) (originalTierCfg h (some (.move .saveTrace)) [(32,encodeSteinerUnaryForestOriginalRankedTier h graph arrivals tape coords)])
      (originalTierCfg h (some originalTierDrawLabel) [(32,draw),(85,trace.reverse)]) (trace.length+1) := by
  let trace := originalTierTape h graph arrivals
  let draw := (encodeSteinerUnaryForestOriginalRankedDraw graph tape coords).map originalTierDrawWire
  let start : List (Fin 88 × List OriginalTierSymbol) := [(32,trace++originalTierBoundary::draw)]
  let saved : List (Fin 88 × List OriginalTierSymbol) := [(32,draw),(85,trace.reverse)]
  let part := originalTierMove .saveTrace
  have clear : originalTierBoundary ∉ trace := by
    intro mem
    change originalTierBoundary ∈ originalTierTape h graph arrivals at mem
    rw [originalTierTape,List.mem_append] at mem
    rcases mem with map | singleton
    · obtain ⟨z,_,eq⟩ := List.mem_map.mp map
      cases eq
    · simp only [List.mem_singleton] at singleton
      cases singleton
  have accepts (token : OriginalTierSymbol) (mem : token ∈ trace) : part.accept (some token) = true := by
    have diff : token ≠ originalTierBoundary := fun eq => clear (eq ▸ mem)
    simp [StackPrefixMove.accept,show part.delimiter = some originalTierBoundary from rfl,diff]
  have shape : part.afterTapes trace (originalTierBoundary::draw) (originalTierTapes start) = originalTierTapes saved := by
    change Function.update (Function.update (originalTierTapes start) 85 ([]++trace.reverse++[])) 32 draw = _
    simp only [List.nil_append,List.append_nil]
    funext slot
    by_cases live : slot = 32 <;> by_cases held : slot = 85 <;> simp [originalTierTapes,start,saved,Function.update_apply,live,held]
  have run := part.run (host := originalTierProgram h) rfl trace (originalTierBoundary::draw) (originalTierTapes start) rfl accepts rfl
  rw [shape] at run
  exact run

private noncomputable def originalTierRunDraw (h : ℕ) {n : ℕ} (graph : List (Fin n × Fin n)) (tape : List Bool)
    (coords : SteinerForestSeedLegCoordinates) (reply : SteinerForestOriginalRankedDrawReply)
    (valid : SteinerForestOriginalRankedDrawCorrespondence h graph tape coords reply) (trace : List OriginalTierSymbol) :
    let raw := encodeSteinerUnaryForestOriginalRankedDraw graph tape coords
    let out := steinerUnaryForestOriginalRankedDrawAnswer h graph coords reply
    OriginalTierRun (h := h) (originalTierCfg h (some originalTierDrawLabel) [(32,raw.map originalTierDrawWire),(85,trace)])
      (originalTierCfg h (some .inspect) [(0,out.map originalTierDrawWire),(85,trace)])
      ((steinerUnaryForestOriginalRankedDrawClock h).eval raw.length) := by
  let raw := encodeSteinerUnaryForestOriginalRankedDraw graph tape coords
  let out := steinerUnaryForestOriginalRankedDrawAnswer h graph coords reply
  let extra := originalTierTapes [(85,trace)]
  have spare (slot : Fin 39) : extra (originalTierDrawSlots slot) = [] := by fin_cases slot <;> rfl
  have entered := StackIndexEmbedding.mountedReturn_mappedSingleton originalTierDrawSlots originalTierDrawTag .inspect extra spare
    (initList (OriginalTierDraw h) raw) 32 raw originalTierDrawLabel originalTierInitial rfl rfl (fun _ => rfl)
  have left := StackIndexEmbedding.mountedReturn_mappedSingleton originalTierDrawSlots originalTierDrawTag .inspect extra spare
    (haltList (OriginalTierDraw h) out) 0 out .inspect originalTierInitial rfl rfl (fun _ => rfl)
  have child : TM2OutputsInTime (OriginalTierDraw h) raw (some out) ((steinerUnaryForestOriginalRankedDrawClock h).eval raw.length) :=
    steinerUnaryForestOriginalRankedDrawMachine_run h graph tape coords reply valid
  have run := StackIndexEmbedding.mountedReturn_run originalTierDrawSlots originalTierDrawTag .inspect extra
    (base := (OriginalTierDraw h).m) (host := originalTierProgram h) (fun _ => rfl) child
  rw [entered,left] at run
  exact run

private def originalTierJoinedWord (packet : SteinerForestRankedDrawJoinInput) : List OriginalTierSymbol :=
  (steinerUnaryForestRankedDrawJoinAnswer packet).map originalTierJoinedWire

private def originalTierOldHeader (width tier : ℕ) : List OriginalTierSymbol :=
  List.replicate width originalTierOldTally++originalTierOldBoundary::(List.replicate tier originalTierOldTally++[originalTierOldBoundary])

private theorem originalTierDrawWords (h : ℕ) {n : ℕ} (graph : List (Fin n × Fin n)) (coords : SteinerForestSeedLegCoordinates)
    (packet : SteinerForestRankedDrawJoinInput) :
    (steinerUnaryForestOriginalRankedDrawAnswer h graph coords (.words packet)).map originalTierDrawWire =
      originalTierOldHeader (originalTierWidth h graph) coords.tier++originalTierJoinedWord packet := by
  let token : SteinerSeedLowCellLookupSymbol := Sum.inr (steinerGraphSeedWordSymbol (some true))
  let count := originalTierWidth h graph
  let tier := coords.tier
  have header : steinerForestOriginalCopiedAddressControls count tier =
      List.replicate count token++Sum.inl ()::(List.replicate tier token++[Sum.inl ()]) := rfl
  change ((steinerForestOriginalCopiedAddressControls count tier).map _++(steinerUnaryForestRankedDrawJoinAnswer packet).map Sum.inl).map originalTierDrawWire = _
  rw [header]
  simp only [originalTierOldHeader,originalTierJoinedWord,List.map_append,List.map_cons,List.map_map,List.map_replicate,List.map_nil]
  rfl

private def originalTierNewHeader (count : ℕ) : List OriginalTierSymbol := List.replicate count originalTierNewTally++[originalTierFrameBoundary]

private theorem originalTierSolverInput (h : ℕ) {n : ℕ} (graph arrivals : List (Fin n × Fin n)) (width tier : ℕ)
    (packet : SteinerForestRankedDrawJoinInput) :
    (encodeSteinerUnaryForestRankedTierFrame h graph arrivals width tier packet).map originalTierWire =
      originalTierNewHeader width++(originalTierNewHeader tier++(originalTierTape h graph arrivals++originalTierJoinedWord packet)) := by
  let tally : SteinerForestRankedTierFrameSymbol := Sum.inr (Sum.inl (Sum.inr (steinerOriginalRankedHistoryWire (Sum.inr (some true)))))
  change (List.replicate width tally++Sum.inl ()::(List.replicate tier tally++Sum.inl ()::
    ((encodeSteinerUnaryForestOriginalCapacities h graph arrivals).map (fun entry => Sum.inr (Sum.inl (Sum.inr (Sum.inr entry))))++
      Sum.inl ()::(steinerUnaryForestRankedDrawJoinAnswer packet).map (fun a => Sum.inr (Sum.inr a))))).map originalTierWire = _
  simp only [originalTierNewHeader,originalTierTape,originalTierJoinedWord,List.map_append,List.map_cons,List.map_map,List.map_replicate,
    List.append_assoc,List.cons_append,List.nil_append]
  rfl

private def originalTierTick (h : ℕ) (label : OriginalTierLabel) (next : Option OriginalTierLabel)
    (before after : List (Fin 88 × List OriginalTierSymbol))
    (transition : TM2.stepAux (originalTierProgram h label) originalTierInitial (originalTierTapes before) = originalTierCfg h next after) :
    OriginalTierRun (h := h) (originalTierCfg h (some label) before) (originalTierCfg h next after) 1 :=
  ⟨⟨1,congrArg some transition⟩,le_rfl⟩

private def originalTierOutcome : SteinerForestOriginalRankedDrawReply → OriginalTierLabel
  | .words _ => .scan true
  | _ => .discard

private def originalTierInspect (h : ℕ) {n : ℕ} (graph : List (Fin n × Fin n)) (coords : SteinerForestSeedLegCoordinates)
    (reply : SteinerForestOriginalRankedDrawReply) (trace : List OriginalTierSymbol) :
    let word := (steinerUnaryForestOriginalRankedDrawAnswer h graph coords reply).map originalTierDrawWire
    OriginalTierRun (h := h) (originalTierCfg h (some .inspect) [(0,word),(85,trace)])
      (originalTierCfg h (some (originalTierOutcome reply)) [(0,word),(85,trace)]) 1 := by
  cases reply with
  | words packet =>
    dsimp only
    rw [originalTierDrawWords]
    have positive : originalTierWidth h graph = (forestScale graph.toFinset h).log2+1 := rfl
    rw [positive]
    refine originalTierTick h .inspect _ _ _ ?_
    apply congrArg (TM2.Cfg.mk (some (OriginalTierLabel.scan true)) originalTierInitial)
    funext slot; fin_cases slot <;> rfl
  | sampleShort =>
    refine originalTierTick h .inspect _ _ _ ?_
    apply congrArg (TM2.Cfg.mk (some OriginalTierLabel.discard) originalTierInitial)
    funext slot; fin_cases slot <;> rfl
  | decodeShort unread =>
    refine originalTierTick h .inspect _ _ _ ?_
    apply congrArg (TM2.Cfg.mk (some OriginalTierLabel.discard) originalTierInitial)
    funext slot; fin_cases slot <;> rfl

private def originalTierDiscard (h : ℕ) (trace word : List OriginalTierSymbol) :
    OriginalTierRun (h := h) (originalTierCfg h (some .discard) [(0,word),(85,trace)]) (originalTierCfg h none [(0,word)]) (trace.length+1) := by
  induction trace with
  | nil =>
    refine originalTierTick h .discard none _ _ ?_
    apply congrArg (TM2.Cfg.mk none originalTierInitial)
    funext slot; fin_cases slot <;> rfl
  | cons first rest ih =>
    have tick : OriginalTierRun (h := h) (originalTierCfg h (some .discard) [(0,word),(85,first::rest)])
        (originalTierCfg h (some .discard) [(0,word),(85,rest)]) 1 := by
      refine originalTierTick h .discard _ _ _ ?_
      apply congrArg (TM2.Cfg.mk (some OriginalTierLabel.discard) originalTierInitial)
      funext slot; fin_cases slot <;> rfl
    simpa only [List.length_cons,Nat.add_comm 1] using originalTierThen tick ih

private def originalTierReadField (h : ℕ) (width : Bool) (count : ℕ) (tail trace other built : List OriginalTierSymbol) :
    let entry := [(0,List.replicate count originalTierOldTally++originalTierOldBoundary::tail),(85,trace),
      (86,if width then built else other),(87,if width then other else built)]
    let field := originalTierFrameBoundary::(List.replicate count originalTierNewTally++built)
    let into := [(0,tail),(85,trace),(86,if width then field else other),(87,if width then other else field)]
    OriginalTierRun (h := h) (originalTierCfg h (some (.scan width)) entry) (originalTierCfg h (some (originalTierScanNext width)) into) (count+1) := by
  induction count generalizing built with
  | zero =>
    refine originalTierTick h (.scan width) _ _ _ ?_
    cases width <;> apply congrArg (TM2.Cfg.mk _ originalTierInitial)
    all_goals funext slot; fin_cases slot <;> rfl
  | succ count ih =>
    let rest := List.replicate count originalTierOldTally++originalTierOldBoundary::tail
    let before : List (Fin 88 × List OriginalTierSymbol) := [(0,originalTierOldTally::rest),(85,trace),
      (86,if width then built else other),(87,if width then other else built)]
    let saved : List (Fin 88 × List OriginalTierSymbol) := [(0,rest),(85,trace),
      (86,if width then originalTierNewTally::built else other),(87,if width then other else originalTierNewTally::built)]
    have tick : OriginalTierRun (h := h) (originalTierCfg h (some (.scan width)) before) (originalTierCfg h (some (.scan width)) saved) 1 := by
      refine originalTierTick h (.scan width) _ _ _ ?_
      cases width <;> apply congrArg (TM2.Cfg.mk _ originalTierInitial)
      all_goals funext slot; fin_cases slot <;> rfl
    have run := originalTierThen tick (ih (originalTierNewTally::built))
    have tailBuilt : List.replicate count originalTierNewTally++originalTierNewTally::built =
        List.replicate (count+1) originalTierNewTally++built := by
      rw [List.replicate_succ']
      simp only [List.append_assoc,List.singleton_append]
    simp only [tailBuilt] at run
    simpa only [before,rest,List.replicate_succ,List.cons_append,Nat.add_comm 1] using run

private theorem originalTierArchiveHeader (count : ℕ) :
    originalTierFrameBoundary::List.replicate count originalTierNewTally = (originalTierNewHeader count).reverse := by
  simp only [originalTierNewHeader,List.reverse_append,List.reverse_cons,List.reverse_nil,List.nil_append,List.reverse_replicate,List.singleton_append]

private def originalTierRecoverTrace (h : ℕ) (trace width tier joined : List OriginalTierSymbol) :
    OriginalTierRun (h := h) (originalTierCfg h (some (.move .feedTrace)) [(0,joined),(85,trace.reverse),(86,width.reverse),(87,tier.reverse)])
      (originalTierCfg h (some originalTierSolverLabel) [(0,width++(tier++(trace++joined)))])
      (trace.length+width.length+tier.length+3) := by
  let start : List (Fin 88 × List OriginalTierSymbol) := [(0,joined),(85,trace.reverse),(86,width.reverse),(87,tier.reverse)]
  let traced : List (Fin 88 × List OriginalTierSymbol) := [(0,trace++joined),(86,width.reverse),(87,tier.reverse)]
  let tiered : List (Fin 88 × List OriginalTierSymbol) := [(0,tier++(trace++joined)),(86,width.reverse)]
  let framed : List (Fin 88 × List OriginalTierSymbol) := [(0,width++(tier++(trace++joined)))]
  have stepTrace := originalTierMoveAll h .feedTrace trace.reverse start traced rfl rfl (by
    change Function.update (Function.update (originalTierTapes start) 0 ([]++trace.reverse.reverse++joined)) 85 [] = _
    simp only [List.nil_append,List.reverse_reverse]
    funext slot
    by_cases live : slot = 0 <;> by_cases held : slot = 85 <;> simp [originalTierTapes,start,traced,Function.update_apply,live,held])
  have stepTier := originalTierMoveAll h .feedTier tier.reverse traced tiered rfl rfl (by
    change Function.update (Function.update (originalTierTapes traced) 0 ([]++tier.reverse.reverse++(trace++joined))) 87 [] = _
    simp only [List.nil_append,List.reverse_reverse]
    funext slot
    by_cases live : slot = 0 <;> by_cases held : slot = 87 <;> simp [originalTierTapes,traced,tiered,Function.update_apply,live,held])
  have stepWidth := originalTierMoveAll h .feedWidth width.reverse tiered framed rfl rfl (by
    change Function.update (Function.update (originalTierTapes tiered) 0 ([]++width.reverse.reverse++(tier++(trace++joined)))) 86 [] = _
    simp only [List.nil_append,List.reverse_reverse]
    funext slot
    by_cases live : slot = 0 <;> by_cases held : slot = 86 <;> simp [originalTierTapes,tiered,framed,Function.update_apply,live,held])
  have run := originalTierThen (originalTierThen stepTrace stepTier) stepWidth
  refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
  simp only [List.length_reverse]
  omega

private def originalTierPrepareSolver (h : ℕ) {n : ℕ} (graph arrivals : List (Fin n × Fin n))
    (coords : SteinerForestSeedLegCoordinates) (packet : SteinerForestRankedDrawJoinInput) :
    let width := originalTierWidth h graph
    let tier := coords.tier
    let trace := originalTierTape h graph arrivals
    let out := (steinerUnaryForestOriginalRankedDrawAnswer h graph coords (.words packet)).map originalTierDrawWire
    let solver := (encodeSteinerUnaryForestRankedTierFrame h graph arrivals width tier packet).map originalTierWire
    OriginalTierRun (h := h) (originalTierCfg h (some (.scan true)) [(0,out),(85,trace.reverse)])
      (originalTierCfg h (some originalTierSolverLabel) [(0,solver)]) (2*(width+tier)+trace.length+7) := by
  let width := originalTierWidth h graph
  let tier := coords.tier
  let draw := originalTierJoinedWord packet
  let trace := originalTierTape h graph arrivals
  let tail := List.replicate tier originalTierOldTally++originalTierOldBoundary::draw
  let widthField := originalTierNewHeader width
  let tierField := originalTierNewHeader tier
  let word := (steinerUnaryForestOriginalRankedDrawAnswer h graph coords (.words packet)).map originalTierDrawWire
  let solver := (encodeSteinerUnaryForestRankedTierFrame h graph arrivals width tier packet).map originalTierWire
  have extractWidth := originalTierReadField h true width tail trace.reverse [] []
  have extractTier := originalTierReadField h false tier draw trace.reverse widthField.reverse []
  dsimp only at extractWidth extractTier
  simp only [Bool.false_eq_true,ite_true,ite_false,List.append_nil,originalTierArchiveHeader] at extractWidth extractTier
  have shape : word = List.replicate width originalTierOldTally++originalTierOldBoundary::tail := by
    change (steinerUnaryForestOriginalRankedDrawAnswer h graph coords (.words packet)).map originalTierDrawWire = _
    rw [originalTierDrawWords]
    simp only [originalTierOldHeader,tail,List.append_assoc,List.cons_append,List.nil_append]
    rfl
  have beginning : originalTierCfg h (some (.scan true)) [(0,word),(85,trace.reverse)] =
      originalTierCfg h (some (.scan true)) [(0,List.replicate width originalTierOldTally++originalTierOldBoundary::tail),
        (85,trace.reverse),(86,[]),(87,[])] := by
    rw [shape]
    apply congrArg (TM2.Cfg.mk (some (OriginalTierLabel.scan true)) originalTierInitial)
    funext slot
    simp [originalTierTapes,Function.update_apply]
  have fed := originalTierRecoverTrace h trace widthField tierField draw
  rw [← show solver = widthField++(tierField++(trace++draw)) from originalTierSolverInput h graph arrivals width tier packet] at fed
  have run := originalTierThen (originalTierThen extractWidth extractTier) fed
  rw [← beginning] at run
  refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
  change width+1+(tier+1)+(trace.length+widthField.length+tierField.length+3) ≤ 2*(width+tier)+trace.length+7
  simp only [widthField,tierField,originalTierNewHeader,List.length_append,List.length_replicate,List.length_cons,List.length_nil]
  omega

private noncomputable def originalTierRunSolver (h : ℕ) {n : ℕ} (graph arrivals : List (Fin n × Fin n)) (width tier : ℕ)
    (packet : SteinerForestRankedDrawJoinInput) :
    let raw := encodeSteinerUnaryForestRankedTierFrame h graph arrivals width tier packet
    let out := steinerUnaryForestRankedTierJoinedAnswer h graph arrivals width tier packet
    OriginalTierRun (h := h) (originalTierCfg h (some originalTierSolverLabel) [(0,raw.map originalTierWire)])
      (originalTierCfg h none [(0,out.map originalTierWire)]) ((steinerUnaryForestRankedTierJoinedClock h).eval raw.length+1) := by
  let raw := encodeSteinerUnaryForestRankedTierFrame h graph arrivals width tier packet
  let out := steinerUnaryForestRankedTierJoinedAnswer h graph arrivals width tier packet
  let extra := originalTierTapes []
  have spare (slot : Fin 85) : extra (originalTierSolverSlots slot) = [] := rfl
  have entered := StackIndexEmbedding.mountedReturn_mappedSingleton originalTierSolverSlots originalTierSolverTag .finish extra spare
    (initList OriginalTierSolver raw) 0 raw originalTierSolverLabel originalTierInitial rfl rfl (fun _ => rfl)
  have left := StackIndexEmbedding.mountedReturn_mappedSingleton originalTierSolverSlots originalTierSolverTag .finish extra spare
    (haltList OriginalTierSolver out) 0 out .finish originalTierInitial rfl rfl (fun _ => rfl)
  have child : TM2OutputsInTime OriginalTierSolver raw (some out) ((steinerUnaryForestRankedTierJoinedClock h).eval raw.length) :=
    steinerUnaryForestRankedTierJoinedMachine_run h graph arrivals width tier packet
  have run := StackIndexEmbedding.mountedReturn_run originalTierSolverSlots originalTierSolverTag .finish extra
    (base := OriginalTierSolver.m) (host := originalTierProgram h) (fun _ => rfl) child
  rw [entered,left] at run
  have finish : OriginalTierRun (h := h) (originalTierCfg h (some .finish) [(0,out.map originalTierWire)])
      (originalTierCfg h none [(0,out.map originalTierWire)]) 1 := ⟨⟨1,rfl⟩,le_rfl⟩
  exact originalTierThen run finish

private theorem originalTierPolyMono (p : Polynomial ℕ) : Monotone p.eval := by
  intro a b smaller
  change p.eval a ≤ p.eval b
  rw [Polynomial.eval_eq_sum_range,Polynomial.eval_eq_sum_range]
  exact Finset.sum_le_sum (fun _ _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left smaller _))

private theorem originalTierInputLength (h : ℕ) {n : ℕ} (graph arrivals : List (Fin n × Fin n)) (tape : List Bool)
    (coords : SteinerForestSeedLegCoordinates) :
    (encodeSteinerUnaryForestOriginalRankedTier h graph arrivals tape coords).length =
      (originalTierTape h graph arrivals).length+(encodeSteinerUnaryForestOriginalRankedDraw graph tape coords).length+1 := by
  simp only [encodeSteinerUnaryForestOriginalRankedTier,List.length_append,List.length_cons,List.length_map]
  omega

private theorem originalTierDrawSize_le (h : ℕ) {n : ℕ} (graph arrivals : List (Fin n × Fin n)) (tape : List Bool)
    (coords : SteinerForestSeedLegCoordinates) :
    (encodeSteinerUnaryForestOriginalRankedDraw graph tape coords).length ≤ (encodeSteinerUnaryForestOriginalRankedTier h graph arrivals tape coords).length := by
  rw [originalTierInputLength]
  omega

private theorem originalTierDrawAnswerSize_le (h : ℕ) {n : ℕ} (graph arrivals : List (Fin n × Fin n)) (tape : List Bool)
    (coords : SteinerForestSeedLegCoordinates) (reply : SteinerForestOriginalRankedDrawReply)
    (valid : SteinerForestOriginalRankedDrawCorrespondence h graph tape coords reply) :
    (steinerUnaryForestOriginalRankedDrawAnswer h graph coords reply).length ≤
      (steinerUnaryForestOriginalRankedDrawFrame h).eval (encodeSteinerUnaryForestOriginalRankedTier h graph arrivals tape coords).length :=
  (steinerUnaryForestOriginalRankedDrawAnswer_length_le h graph tape coords reply valid).trans
    (originalTierPolyMono _ (originalTierDrawSize_le h graph arrivals tape coords))

private theorem originalTierDrawWordLength (h : ℕ) {n : ℕ} (graph : List (Fin n × Fin n)) (coords : SteinerForestSeedLegCoordinates)
    (packet : SteinerForestRankedDrawJoinInput) :
    (steinerUnaryForestOriginalRankedDrawAnswer h graph coords (.words packet)).length =
      originalTierWidth h graph+coords.tier+2+(originalTierJoinedWord packet).length := by
  have size := congrArg List.length (originalTierDrawWords h graph coords packet)
  simp only [originalTierOldHeader,List.length_append,List.length_cons,List.length_replicate,List.length_nil,List.length_map] at size
  omega

private theorem originalTierSolverSize (h : ℕ) {n : ℕ} (graph arrivals : List (Fin n × Fin n)) (coords : SteinerForestSeedLegCoordinates)
    (packet : SteinerForestRankedDrawJoinInput) :
    (encodeSteinerUnaryForestRankedTierFrame h graph arrivals (originalTierWidth h graph) coords.tier packet).length =
      (originalTierTape h graph arrivals).length+(steinerUnaryForestOriginalRankedDrawAnswer h graph coords (.words packet)).length := by
  have size := congrArg List.length (originalTierSolverInput h graph arrivals (originalTierWidth h graph) coords.tier packet)
  simp only [originalTierNewHeader,List.length_append,List.length_cons,List.length_replicate,List.length_nil,List.length_map] at size
  rw [originalTierDrawWordLength]
  omega

private noncomputable def originalTierSolverFrame (h : ℕ) : Polynomial ℕ := Polynomial.X+steinerUnaryForestOriginalRankedDrawFrame h

private theorem originalTierSolverSize_le (h : ℕ) {n : ℕ} (graph arrivals : List (Fin n × Fin n)) (tape : List Bool)
    (coords : SteinerForestSeedLegCoordinates) (packet : SteinerForestRankedDrawJoinInput)
    (valid : SteinerForestOriginalRankedDrawCorrespondence h graph tape coords (.words packet)) :
    (encodeSteinerUnaryForestRankedTierFrame h graph arrivals (originalTierWidth h graph) coords.tier packet).length ≤
      (originalTierSolverFrame h).eval (encodeSteinerUnaryForestOriginalRankedTier h graph arrivals tape coords).length := by
  have sourceSize := originalTierInputLength h graph arrivals tape coords
  have frameSize := originalTierDrawAnswerSize_le h graph arrivals tape coords (.words packet) valid
  rw [originalTierSolverSize]
  simp only [originalTierSolverFrame,Polynomial.eval_add,Polynomial.eval_X]
  omega

/-- Charge the original draw program and the tier solver together with their linear tape transfers. -/
noncomputable def steinerUnaryForestOriginalRankedTierClock (h : ℕ) : Polynomial ℕ :=
  steinerUnaryForestOriginalRankedDrawClock h+(steinerUnaryForestRankedTierJoinedClock h).comp (originalTierSolverFrame h)+
    Polynomial.C 2*(Polynomial.X+steinerUnaryForestOriginalRankedDrawFrame h)+Polynomial.C 10

/-- Execute one tier using only original graph, arrival, and seed words with the leg coordinates. -/
noncomputable def steinerUnaryForestOriginalRankedTierMachine_run (h : ℕ) {n : ℕ} (graph arrivals : List (Fin n × Fin n)) (tape : List Bool)
    (coords : SteinerForestSeedLegCoordinates) (reply : SteinerForestOriginalRankedDrawReply)
    (valid : SteinerForestOriginalRankedDrawCorrespondence h graph tape coords reply) :
    let raw := encodeSteinerUnaryForestOriginalRankedTier h graph arrivals tape coords
    let out := steinerUnaryForestOriginalRankedTierAnswer h graph arrivals coords reply
    TM2OutputsInTime (steinerUnaryForestOriginalRankedTierMachine h) raw (some out) ((steinerUnaryForestOriginalRankedTierClock h).eval raw.length) := by
  let raw := encodeSteinerUnaryForestOriginalRankedTier h graph arrivals tape coords
  let out := steinerUnaryForestOriginalRankedTierAnswer h graph arrivals coords reply
  let trace := originalTierTape h graph arrivals
  let X := raw.length
  let drawInput := encodeSteinerUnaryForestOriginalRankedDraw graph tape coords
  let drawWord := (steinerUnaryForestOriginalRankedDrawAnswer h graph coords reply).map originalTierDrawWire
  have saved := originalTierPrepare h graph arrivals tape coords
  have draw := originalTierRunDraw h graph tape coords reply valid trace.reverse
  have inspect := originalTierInspect h graph coords reply trace.reverse
  have first := originalTierThen (originalTierThen saved draw) inspect
  have traceFit : trace.length ≤ X := by
    have size : X = trace.length+drawInput.length+1 := originalTierInputLength h graph arrivals tape coords
    omega
  have readerTime : (steinerUnaryForestOriginalRankedDrawClock h).eval drawInput.length ≤ (steinerUnaryForestOriginalRankedDrawClock h).eval X :=
    originalTierPolyMono _ (originalTierDrawSize_le h graph arrivals tape coords)
  have run : OriginalTierRun (h := h) (originalTierCfg h (some (.move .saveTrace)) [(32,raw)]) (originalTierCfg h none [(0,out)])
      ((steinerUnaryForestOriginalRankedTierClock h).eval X) := by
    cases reply
    case words packet =>
      let width := originalTierWidth h graph
      let wRaw := encodeSteinerUnaryForestRankedTierFrame h graph arrivals width coords.tier packet
      have frame := originalTierPrepareSolver h graph arrivals coords packet
      have finished := originalTierRunSolver h graph arrivals width coords.tier packet
      have execution := originalTierThen (originalTierThen first frame) finished
      have drawBound : (steinerUnaryForestOriginalRankedDrawAnswer h graph coords (.words packet)).length ≤
          (steinerUnaryForestOriginalRankedDrawFrame h).eval X := originalTierDrawAnswerSize_le h graph arrivals tape coords (.words packet) valid
      have controlsFit : width+coords.tier ≤ (steinerUnaryForestOriginalRankedDrawFrame h).eval X := by
        have size : (steinerUnaryForestOriginalRankedDrawAnswer h graph coords (.words packet)).length =
            width+coords.tier+2+(originalTierJoinedWord packet).length := originalTierDrawWordLength h graph coords packet
        omega
      have workerTime : (steinerUnaryForestRankedTierJoinedClock h).eval wRaw.length ≤
          (steinerUnaryForestRankedTierJoinedClock h).eval ((originalTierSolverFrame h).eval X) :=
        originalTierPolyMono _ (originalTierSolverSize_le h graph arrivals tape coords packet valid)
      refine ⟨execution.toEvalsTo,execution.steps_le_m.trans ?_⟩
      change trace.length+1+(steinerUnaryForestOriginalRankedDrawClock h).eval drawInput.length+1+
        (2*(width+coords.tier)+trace.length+7)+((steinerUnaryForestRankedTierJoinedClock h).eval wRaw.length+1) ≤ _
      simp only [steinerUnaryForestOriginalRankedTierClock,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_C,Polynomial.eval_comp]
      omega
    all_goals
      have discard := originalTierDiscard h trace.reverse drawWord
      have execution := originalTierThen first discard
      refine ⟨execution.toEvalsTo,execution.steps_le_m.trans ?_⟩
      change trace.length+1+(steinerUnaryForestOriginalRankedDrawClock h).eval drawInput.length+1+(trace.reverse.length+1) ≤ _
      simp only [List.length_reverse,steinerUnaryForestOriginalRankedTierClock,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_C]
      omega
  have init : originalTierCfg h (some (.move .saveTrace)) [(32,raw)] = initList (steinerUnaryForestOriginalRankedTierMachine h) raw := by
    apply congrArg (TM2.Cfg.mk (some (OriginalTierLabel.move .saveTrace)) originalTierInitial)
    funext slot; fin_cases slot <;> rfl
  have halt : originalTierCfg h none [(0,out)] = haltList (steinerUnaryForestOriginalRankedTierMachine h) out := by
    apply congrArg (TM2.Cfg.mk none originalTierInitial)
    funext slot; fin_cases slot <;> rfl
  rw [init,halt] at run
  exact run

/-- The polynomial execution holds for every finite original tape at each canonical leg. -/
noncomputable def steinerUnaryForestOriginalRankedTierMachine_run_original (h : ℕ) {n : ℕ} (graph arrivals : List (Fin n × Fin n)) (tape : List Bool)
    (trial : Fin (earlyTrialCount (Fin n) h)) (root : Fin n) (tier : Fin ((forestScale graph.toFinset h).log2+1))
    (side : Bool) (node : HeightNode (Fin n) h) :
    let coords : SteinerForestSeedLegCoordinates := ⟨trial.val,root.val,tier.val,side,node.val.map Fin.val⟩
    let raw := encodeSteinerUnaryForestOriginalRankedTier h graph arrivals tape coords
    let out := steinerUnaryForestOriginalRankedTierAnswer h graph arrivals coords (steinerForestOriginalRankedDrawReply h graph tape trial root tier side node)
    TM2OutputsInTime (steinerUnaryForestOriginalRankedTierMachine h) raw (some out) ((steinerUnaryForestOriginalRankedTierClock h).eval raw.length) :=
  steinerUnaryForestOriginalRankedTierMachine_run h graph arrivals tape _ _
    (steinerForestOriginalRankedDrawCorrespondence_original h graph tape trial root tier side node).choose_spec

/-- A complete successful sample returns the actual typed tier decision, later seed fields and unread tape. -/
noncomputable def steinerUnaryForestOriginalRankedTierMachine_run_decoded (h : ℕ) {n : ℕ} (graph arrivals : List (Fin n × Fin n))
    (seed : Fin (steinerBitBudget graph.toFinset h) → Bool) (unread : List Bool)
    (trial : Fin (earlyTrialCount (Fin n) h)) (root : Fin n) (tier : Fin ((forestScale graph.toFinset h).log2+1))
    (side : Bool) (node : HeightNode (Fin n) h) {fields}
    (decoded : steinerGraphSeedFieldsOfTape h graph (List.ofFn seed) = some fields) :
    let coords : SteinerForestSeedLegCoordinates := ⟨trial.val,root.val,tier.val,side,node.val.map Fin.val⟩
    let raw := encodeSteinerUnaryForestOriginalRankedTier h graph arrivals (List.ofFn seed++unread) coords
    Σ suffix : List SteinerGraphSeedStartSymbol,
      let out := steinerUnaryForestOriginalRankedTierAnswer h graph arrivals coords
        (.words (steinerForestRankedDrawJoinInputOfCells h graph.toFinset trial root tier side node (fields.1.map steinerSeedValueWord) suffix))
      TM2OutputsInTime (steinerUnaryForestOriginalRankedTierMachine h) raw (some out) ((steinerUnaryForestOriginalRankedTierClock h).eval raw.length) := by
  intro coords raw
  let original := steinerForestOriginalRankedDrawCorrespondence_words h graph seed unread trial root tier side node decoded
  exact ⟨original.choose,steinerUnaryForestOriginalRankedTierMachine_run h graph arrivals (List.ofFn seed++unread) coords _ original.choose_spec⟩

noncomputable def steinerUnaryForestOriginalRankedTierFrame (h : ℕ) : Polynomial ℕ :=
  steinerUnaryForestOriginalRankedDrawFrame h+(steinerUnaryForestRankedTierJoinedFrame h).comp (originalTierSolverFrame h)

theorem steinerUnaryForestOriginalRankedTierAnswer_length_le (h : ℕ) {n : ℕ} (graph arrivals : List (Fin n × Fin n)) (tape : List Bool)
    (coords : SteinerForestSeedLegCoordinates) (reply : SteinerForestOriginalRankedDrawReply)
    (valid : SteinerForestOriginalRankedDrawCorrespondence h graph tape coords reply) :
    (steinerUnaryForestOriginalRankedTierAnswer h graph arrivals coords reply).length ≤
      (steinerUnaryForestOriginalRankedTierFrame h).eval (encodeSteinerUnaryForestOriginalRankedTier h graph arrivals tape coords).length := by
  let X := (encodeSteinerUnaryForestOriginalRankedTier h graph arrivals tape coords).length
  have drawFit := originalTierDrawAnswerSize_le h graph arrivals tape coords reply valid
  cases reply
  case words packet =>
    have fit : (steinerUnaryForestRankedTierJoinedAnswer h graph arrivals (originalTierWidth h graph) coords.tier packet).length ≤
        (steinerUnaryForestRankedTierJoinedFrame h).eval ((originalTierSolverFrame h).eval X) :=
      (steinerUnaryForestRankedTierJoinedAnswer_length_le h graph arrivals (originalTierWidth h graph) coords.tier packet).trans
        (originalTierPolyMono _ (originalTierSolverSize_le h graph arrivals tape coords packet valid))
    simp only [steinerUnaryForestOriginalRankedTierAnswer,List.length_map,steinerUnaryForestOriginalRankedTierFrame,Polynomial.eval_add,Polynomial.eval_comp]
    exact fit.trans (Nat.le_add_left _ _)
  all_goals
    simp only [steinerUnaryForestOriginalRankedTierAnswer,List.length_map,steinerUnaryForestOriginalRankedTierFrame,Polynomial.eval_add]
    exact drawFit.trans (Nat.le_add_right _ _)

end OnlineReachabilityPreservers
