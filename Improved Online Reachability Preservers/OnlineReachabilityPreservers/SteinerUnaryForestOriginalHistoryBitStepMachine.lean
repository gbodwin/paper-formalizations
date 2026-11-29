import OnlineReachabilityPreservers.SteinerUnaryForestHistoryBitStepMachine
import OnlineReachabilityPreservers.SteinerUnaryForestOriginalCapacityReadMachine

/-! Run the ancestor step on a capacity read from the original trace. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

/-- The tier state and the low-first draw supplied for one history step. -/
structure SteinerForestOriginalHistoryInput where
  sampleTier : ℕ
  tier : ℕ
  parent : ℕ
  draw : List Bool

private abbrev OriginalHistoryBitSymbol := Bool ⊕ SteinerWeightedRoundingContextSymbol

/-- Use the same optional binary symbols as the capacity reader under the outer tag. -/
def steinerForestOriginalHistoryBitSymbol (symbol : Option Bool) : OriginalHistoryBitSymbol :=
  Sum.inr (steinerForestOriginalCapacityReadSymbol symbol)

private def originalHistoryBitHeader (state : SteinerForestOriginalHistoryInput) : List Bool :=
  encodeSteinerUnaryFactorProduct [state.sampleTier,state.tier,state.parent]

private def originalHistoryBitField (word : List Bool) : List OriginalHistoryBitSymbol :=
  word.map (steinerForestOriginalHistoryBitSymbol ∘ some)

private def originalHistoryBitChildInput (state : SteinerForestOriginalHistoryInput) (capacity : List Bool) :
    SteinerForestHistoryBitInput :=
  ⟨state.sampleTier,state.tier,state.parent,capacity,state.draw⟩

/-- Supply the tier state and draw, followed by one original trace and ranked capacity query. -/
def encodeSteinerUnaryForestOriginalHistoryBitStep {n : ℕ} (h : ℕ) (graph arrivals : List (Fin n × Fin n))
    (row column : ℕ) (state : SteinerForestOriginalHistoryInput) : List OriginalHistoryBitSymbol :=
  originalHistoryBitField (originalHistoryBitHeader state)++Sum.inl false::
    (originalHistoryBitField state.draw++Sum.inl true::
      (encodeSteinerUnaryForestOriginalCapacityRead h graph arrivals row column).map Sum.inr)

/-- A missing cell gives an empty result. A present cell drives the exact history step. -/
def steinerUnaryForestOriginalHistoryBitStepAnswer {n : ℕ} (h : ℕ) (graph arrivals : List (Fin n × Fin n))
    (row column : ℕ) (state : SteinerForestOriginalHistoryInput) : List (Option Bool) :=
  match steinerUnaryForestOriginalCapacityReadAnswer h graph arrivals row column with
  | [] => []
  | _::digits => steinerUnaryForestHistoryBitStepAnswer (originalHistoryBitChildInput state (digits.filterMap id))

private theorem originalHistoryBitAnswer_present {n : ℕ} (h : ℕ) (graph arrivals : List (Fin n × Fin n))
    (row column : ℕ) (state : SteinerForestOriginalHistoryInput) (capacity : List Bool)
    (read : steinerUnaryForestOriginalCapacityReadAnswer h graph arrivals row column = none::capacity.map some) :
    steinerUnaryForestOriginalHistoryBitStepAnswer h graph arrivals row column state =
      steinerUnaryForestHistoryBitStepAnswer (originalHistoryBitChildInput state capacity) := by
  simp only [steinerUnaryForestOriginalHistoryBitStepAnswer,read,List.filterMap_map,Function.comp_def,id_eq,List.filterMap_some]

/-- At an original nonroot forest node, the selected cell gives the cutoff
of the original fractional run. The next code is the clipped ancestor minimum. -/
theorem steinerUnaryForestOriginalHistoryBitStepAnswer_cutoff {n : ℕ} (h : ℕ) (graph arrivals : List (Fin n × Fin n))
    (root : Fin n) (side : Bool) (node : HeightNode (Fin n) h) (nonroot : node ≠ heightRoot)
    (tier : Fin ((forestScale graph.toFinset h).log2+1)) (draw : List Bool) :
    let G := graph.toFinset
    let scale := forestScale G h
    let exponent := scale.log2+1
    let units := forestLegUnits G (forestFractionalRun G h arrivals).1 scale root side
    let clipped := fun v => min (units v) scale
    let labels := steinerForestNetworkIndex n h
    let edge := heightForestLegArc root side node
    let key := (labels.prodCongr labels) (forestNetworkCopy.prodMap forestNetworkCopy edge)
    let state : SteinerForestOriginalHistoryInput :=
      ⟨exponent,tier.val,steinerHistoryCapacityWidth tier.val clipped (heightParent node),draw⟩
    steinerUnaryForestOriginalHistoryBitStepAnswer h graph arrivals key.1.val key.2.val state =
      (decide (binaryWordValue draw < historyCutoff exponent tier.val units node)::
        List.replicate (steinerHistoryCapacityWidth tier.val clipped node) true).map some := by
  let G := graph.toFinset
  let scale := forestScale G h
  let exponent := scale.log2+1
  let units := forestLegUnits G (forestFractionalRun G h arrivals).1 scale root side
  let clipped := fun v => min (units v) scale
  let labels := steinerForestNetworkIndex n h
  let edge := heightForestLegArc root side node
  let key := (labels.prodCongr labels) (forestNetworkCopy.prodMap forestNetworkCopy edge)
  let state : SteinerForestOriginalHistoryInput :=
    ⟨exponent,tier.val,steinerHistoryCapacityWidth tier.val clipped (heightParent node),draw⟩
  obtain ⟨capacity,read,value⟩ := steinerUnaryForestOriginalCapacityReadAnswer_copied h graph arrivals edge
  have readCell : steinerUnaryForestOriginalCapacityReadAnswer h graph arrivals key.1.val key.2.val = none::capacity.map some :=
    read
  have valueCell : binaryWordValue capacity = clipped node := value
  change steinerUnaryForestOriginalHistoryBitStepAnswer h graph arrivals key.1.val key.2.val state = _
  rw [originalHistoryBitAnswer_present _ _ _ _ _ _ capacity readCell]
  have fit : tier.val ≤ exponent := tier.isLt.le
  have exact := steinerUnaryForestHistoryBitStepAnswer_cutoff exponent tier.val fit clipped node nonroot capacity draw valueCell
  change steinerUnaryForestHistoryBitStepAnswer (originalHistoryBitChildInput state capacity) = _ at exact
  rw [exact]
  have scaleFits : 2^tier.val ≤ scale :=
    (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (Nat.le_of_lt_succ tier.isLt)).trans
      (Nat.log2_self_le (forestScale_pos G h).ne')
  rw [historyCutoff_clip_units exponent tier.val scale scaleFits units node]

private abbrev OriginalHistoryBitRead := steinerUnaryForestOriginalCapacityReadMachine
private abbrev OriginalHistoryBitStep := steinerUnaryForestHistoryBitStepMachine
private instance : Fintype OriginalHistoryBitRead.Λ := OriginalHistoryBitRead.ΛFin
private instance : Fintype OriginalHistoryBitRead.σ := OriginalHistoryBitRead.σFin
private instance : Fintype OriginalHistoryBitStep.Λ := OriginalHistoryBitStep.ΛFin
private instance : Fintype OriginalHistoryBitStep.σ := OriginalHistoryBitStep.σFin

private inductive OriginalHistoryBitMove where
  | saveHeader | saveDraw | saveCell | restoreDraw | restoreCell | restoreHeader
  deriving DecidableEq

private instance : Fintype OriginalHistoryBitMove where
  elems := {.saveHeader,.saveDraw,.saveCell,.restoreDraw,.restoreCell,.restoreHeader}
  complete := by intro part; cases part <;> simp

private inductive OriginalHistoryBitLabel where
  | move (part : OriginalHistoryBitMove)
  | query (label : OriginalHistoryBitRead.Λ) | inspect | erase | finishMissing
  | step (label : OriginalHistoryBitStep.Λ) | finish
  deriving Fintype

private abbrev OriginalHistoryBitRegister :=
  Option OriginalHistoryBitSymbol × OriginalHistoryBitRead.σ × OriginalHistoryBitStep.σ
private abbrev OriginalHistoryBitCode :=
  StackMachineTag.Program (Fin 82) OriginalHistoryBitSymbol OriginalHistoryBitLabel OriginalHistoryBitRegister
private abbrev OriginalHistoryBitTapes := Fin 82 → List OriginalHistoryBitSymbol

private def originalHistoryBitRemember (seen : Option OriginalHistoryBitSymbol) : OriginalHistoryBitRegister :=
  (seen,OriginalHistoryBitRead.initialState,OriginalHistoryBitStep.initialState)
private def originalHistoryBitInitial := originalHistoryBitRemember none

private def originalHistoryBitReadSlots : Fin 79 ↪ Fin 82 := Fin.castLEEmb (by decide)
private def originalHistoryBitStepSlots : Fin 10 ↪ Fin 82 :=
  (Fin.castLEEmb (by decide)).trans (Equiv.swap (0 : Fin 82) 22).toEmbedding
private def originalHistoryBitEraseSlots : Fin 2 ↪ Fin 82 :=
  ((Fin.castLEEmb (by decide)).trans (Equiv.swap (0 : Fin 82) 79).toEmbedding).trans
    (Equiv.swap (1 : Fin 82) 80).toEmbedding

private def originalHistoryBitReadTag : StackMachineTag SteinerWeightedRoundingContextSymbol OriginalHistoryBitSymbol
    OriginalHistoryBitRead.Λ OriginalHistoryBitLabel OriginalHistoryBitRead.σ OriginalHistoryBitRegister where
  writeSymbol := Sum.inr
  readSymbol := Sum.getRight?
  writeLabel := .query
  writeRegister r := (none,r,OriginalHistoryBitStep.initialState)
  readRegister := fun r => r.2.1
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def originalHistoryBitOption : OriginalHistoryBitSymbol → Option (Option Bool)
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr bits))))) => some bits
  | _ => none

private def originalHistoryBitStepTag : StackMachineTag (Option Bool) OriginalHistoryBitSymbol
    OriginalHistoryBitStep.Λ OriginalHistoryBitLabel OriginalHistoryBitStep.σ OriginalHistoryBitRegister where
  writeSymbol := steinerForestOriginalHistoryBitSymbol
  readSymbol := originalHistoryBitOption
  writeLabel := .step
  writeRegister r := (none,OriginalHistoryBitRead.initialState,r)
  readRegister r := r.2.2
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def originalHistoryBitEraseTag : StackMachineTag OriginalHistoryBitSymbol OriginalHistoryBitSymbol
    Unit OriginalHistoryBitLabel (Option OriginalHistoryBitSymbol) OriginalHistoryBitRegister where
  writeSymbol := id
  readSymbol := some
  writeLabel _ := .erase
  writeRegister := originalHistoryBitRemember
  readRegister := Prod.fst
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def originalHistoryBitErase : StackTapeDrain (Fin 2) OriginalHistoryBitSymbol Unit (Option OriginalHistoryBitSymbol) where
  ports := List.finRange 2
  complete := List.mem_finRange
  output := 0
  mark := Sum.inl false
  again := ()
  initial := none
  record := id
  read := id
  read_record _ := rfl

private def originalHistoryBitMove (source destination : Fin 82) (apart : source ≠ destination)
    (delimiter : Option OriginalHistoryBitSymbol) (inserted : List OriginalHistoryBitSymbol)
    (part : OriginalHistoryBitMove) (next : OriginalHistoryBitLabel) :
    StackPrefixMove (Fin 82) OriginalHistoryBitSymbol OriginalHistoryBitLabel OriginalHistoryBitRegister where
  source := source
  destination := destination
  apart := apart
  delimiter := delimiter
  insert := inserted
  again := .move part
  after := some next
  initial := originalHistoryBitInitial
  record := originalHistoryBitRemember
  read := Prod.fst
  read_record _ := rfl

private def originalHistoryBitTransfer : OriginalHistoryBitMove →
    StackPrefixMove (Fin 82) OriginalHistoryBitSymbol OriginalHistoryBitLabel OriginalHistoryBitRegister
  | .saveHeader => originalHistoryBitMove 45 79 (by decide) (some (Sum.inl false)) [] .saveHeader (.move .saveDraw)
  | .saveDraw => originalHistoryBitMove 45 80 (by decide) (some (Sum.inl true)) [] .saveDraw (.query OriginalHistoryBitRead.main)
  | .saveCell => originalHistoryBitMove 22 81 (by decide) none [] .saveCell (.move .restoreDraw)
  | .restoreDraw => originalHistoryBitMove 80 22 (by decide) none [steinerForestOriginalHistoryBitSymbol none] .restoreDraw (.move .restoreCell)
  | .restoreCell => originalHistoryBitMove 81 22 (by decide) none [] .restoreCell (.move .restoreHeader)
  | .restoreHeader => originalHistoryBitMove 79 22 (by decide) none [] .restoreHeader (.step OriginalHistoryBitStep.main)

private instance : DecidableEq OriginalHistoryBitSymbol :=
  @instDecidableEqSum _ _ inferInstance (@instDecidableEqSum _ _ instDecidableEqSteinerForestWeightedStartupSymbol
    (inferInstanceAs (DecidableEq (Unit ⊕ (Unit ⊕ (Bool ⊕ (Bool ⊕ Option Bool)))))))

private def originalHistoryBitNext (label : OriginalHistoryBitLabel) : OriginalHistoryBitCode :=
  load (fun _ => originalHistoryBitInitial) (goto fun _ => label)

private def originalHistoryBitProgram : OriginalHistoryBitLabel → OriginalHistoryBitCode
  | .move part => (originalHistoryBitTransfer part).code
  | .query label => StackIndexEmbedding.statement originalHistoryBitReadSlots
      (originalHistoryBitReadTag.returningStatement .inspect (OriginalHistoryBitRead.m label))
  | .inspect => pop 22 (fun _ => originalHistoryBitRemember) <|
      branch (fun r => r.1.isSome)
        (push 22 (fun r => r.1.getD (Sum.inl false)) (originalHistoryBitNext (.move .saveCell)))
        (originalHistoryBitNext .erase)
  | .erase => StackIndexEmbedding.statement originalHistoryBitEraseSlots
      (originalHistoryBitEraseTag.returningStatement .finishMissing originalHistoryBitErase.code)
  | .finishMissing => pop 79 (fun _ _ => originalHistoryBitInitial) halt
  | .step label => StackIndexEmbedding.statement originalHistoryBitStepSlots
      (originalHistoryBitStepTag.returningStatement .finish (OriginalHistoryBitStep.m label))
  | .finish => load (fun _ => originalHistoryBitInitial) halt

/-- The native query drives the ancestor step when it returns a present capacity word. -/
abbrev steinerUnaryForestOriginalHistoryBitStepMachine : FinTM2 where
  K := Fin 82
  k₀ := 45
  k₁ := 6
  Γ _ := OriginalHistoryBitSymbol
  Λ := OriginalHistoryBitLabel
  σ := OriginalHistoryBitRegister
  m := originalHistoryBitProgram
  main := .move .saveHeader
  initialState := originalHistoryBitInitial

private def originalHistoryBitTapes (fields : List (Fin 82 × List OriginalHistoryBitSymbol)) : OriginalHistoryBitTapes :=
  fields.foldr (fun field prior => Function.update prior field.1 field.2) (fun _ => [])

private def originalHistoryBitCfg (label : Option OriginalHistoryBitLabel) (tapes : OriginalHistoryBitTapes) :
    steinerUnaryForestOriginalHistoryBitStepMachine.Cfg := ⟨label,originalHistoryBitInitial,tapes⟩

private abbrev OriginalHistoryBitRun (a b : steinerUnaryForestOriginalHistoryBitStepMachine.Cfg) (clock : ℕ) :=
  EvalsToInTime steinerUnaryForestOriginalHistoryBitStepMachine.step a (some b) clock
private def originalHistoryBitOne {a b : steinerUnaryForestOriginalHistoryBitStepMachine.Cfg}
    (move : steinerUnaryForestOriginalHistoryBitStepMachine.step a = some b) : OriginalHistoryBitRun a b 1 :=
  ⟨⟨1,move⟩,le_rfl⟩
private def originalHistoryBitThen {a b c : steinerUnaryForestOriginalHistoryBitStepMachine.Cfg} {x y : ℕ}
    (first : OriginalHistoryBitRun a b x) (second : OriginalHistoryBitRun b c y) : OriginalHistoryBitRun a c (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ first second

private def originalHistoryBitSplit
    (part : StackPrefixMove (Fin 82) OriginalHistoryBitSymbol OriginalHistoryBitLabel OriginalHistoryBitRegister)
    (on : originalHistoryBitProgram part.again = part.code) (word : List Bool) (mark : Bool)
    (suffix : List OriginalHistoryBitSymbol) (before after : OriginalHistoryBitTapes)
    (shape : before part.source = originalHistoryBitField word++Sum.inl mark::suffix)
    (boundary : part.delimiter = some (Sum.inl mark))
    (afterShape : part.afterTapes (originalHistoryBitField word) (Sum.inl mark::suffix) before = after)
    (initial : part.initial = originalHistoryBitInitial) :
    OriginalHistoryBitRun (originalHistoryBitCfg (some part.again) before) (originalHistoryBitCfg part.after after)
      ((originalHistoryBitField word).length+1) := by
  have allowed (symbol : OriginalHistoryBitSymbol) (found : symbol ∈ originalHistoryBitField word) :
      part.accept (some symbol) = true := by
    obtain ⟨bit,_,rfl⟩ := List.mem_map.mp found
    simp [StackPrefixMove.accept,boundary,steinerForestOriginalHistoryBitSymbol]
  have stop : part.accept (Sum.inl mark::suffix).head? = false := by simp [StackPrefixMove.accept,boundary]
  have run := part.run (host := originalHistoryBitProgram) on (originalHistoryBitField word)
    (Sum.inl mark::suffix) before shape allowed stop
  rw [afterShape,initial] at run
  exact run

private def originalHistoryBitMoveAll
    (part : StackPrefixMove (Fin 82) OriginalHistoryBitSymbol OriginalHistoryBitLabel OriginalHistoryBitRegister)
    (on : originalHistoryBitProgram part.again = part.code) (word : List OriginalHistoryBitSymbol)
    (before after : OriginalHistoryBitTapes) (shape : before part.source = word)
    (boundary : part.delimiter = none) (afterShape : part.afterTapes word [] before = after)
    (initial : part.initial = originalHistoryBitInitial) :
    OriginalHistoryBitRun (originalHistoryBitCfg (some part.again) before) (originalHistoryBitCfg part.after after)
      (word.length+1) := by
  have run := part.runAll (host := originalHistoryBitProgram) on word before shape boundary
  rw [afterShape,initial] at run
  exact run

private def originalHistoryBitSave {n : ℕ} (h : ℕ) (graph arrivals : List (Fin n × Fin n))
    (row column : ℕ) (state : SteinerForestOriginalHistoryInput) :
    let raw := encodeSteinerUnaryForestOriginalHistoryBitStep h graph arrivals row column state
    let query := (encodeSteinerUnaryForestOriginalCapacityRead h graph arrivals row column).map (Sum.inr (α := Bool))
    let header := originalHistoryBitField (originalHistoryBitHeader state)
    let draw := originalHistoryBitField state.draw
    OriginalHistoryBitRun (originalHistoryBitCfg (some (.move .saveHeader)) (originalHistoryBitTapes [(45,raw)]))
      (originalHistoryBitCfg (some (.query OriginalHistoryBitRead.main))
        (originalHistoryBitTapes [(45,query),(79,header.reverse),(80,draw.reverse)]))
      (header.length+draw.length+2) := by
  let raw := encodeSteinerUnaryForestOriginalHistoryBitStep h graph arrivals row column state
  let query := (encodeSteinerUnaryForestOriginalCapacityRead h graph arrivals row column).map (Sum.inr (α := Bool))
  let header := originalHistoryBitField (originalHistoryBitHeader state)
  let draw := originalHistoryBitField state.draw
  let before := originalHistoryBitTapes [(45,raw)]
  let middle := originalHistoryBitTapes [(45,draw++Sum.inl true::query),(79,header.reverse)]
  let after := originalHistoryBitTapes [(45,query),(79,header.reverse),(80,draw.reverse)]
  let saveHeader := originalHistoryBitTransfer .saveHeader
  let saveDraw := originalHistoryBitTransfer .saveDraw
  have headerShape : saveHeader.afterTapes header (Sum.inl false::(draw++Sum.inl true::query)) before = middle := by
    change Function.update (Function.update before (79 : Fin 82) ([]++header.reverse++before 79)) 45
      (draw++Sum.inl true::query) = _
    have empty : before 79 = [] := rfl
    rw [empty,List.nil_append,List.append_nil]
    unfold before middle
    funext slot
    by_cases live : slot = 45
    · subst slot; rfl
    · by_cases hold : slot = 79
      · subst slot; rfl
      · simp [originalHistoryBitTapes,Function.update_of_ne,live,hold]
  have drawShape : saveDraw.afterTapes draw (Sum.inl true::query) middle = after := by
    change Function.update (Function.update middle (80 : Fin 82) ([]++draw.reverse++middle 80)) 45 query = _
    have empty : middle 80 = [] := rfl
    rw [empty,List.nil_append,List.append_nil]
    unfold middle after
    funext slot
    by_cases live : slot = 45
    · subst slot; rfl
    · by_cases hold : slot = 79
      · subst slot; rfl
      · by_cases other : slot = 80
        · subst slot; rfl
        · simp [originalHistoryBitTapes,Function.update_of_ne,live,hold,other]
  have first := originalHistoryBitSplit saveHeader rfl (originalHistoryBitHeader state) false (draw++Sum.inl true::query)
    before middle rfl rfl headerShape rfl
  have second := originalHistoryBitSplit saveDraw rfl state.draw true query middle after rfl rfl drawShape rfl
  have run := originalHistoryBitThen first second
  refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
  change header.length+1+(draw.length+1) ≤ header.length+draw.length+2
  omega

private noncomputable def originalHistoryBitQueryRun {n : ℕ} (h : ℕ) (graph arrivals : List (Fin n × Fin n))
    (row column : ℕ) (savedHeader savedDraw : List OriginalHistoryBitSymbol) :
    let query := encodeSteinerUnaryForestOriginalCapacityRead h graph arrivals row column
    let answer := steinerUnaryForestOriginalCapacityReadAnswer h graph arrivals row column
    OriginalHistoryBitRun (originalHistoryBitCfg (some (.query OriginalHistoryBitRead.main))
      (originalHistoryBitTapes [(45,query.map Sum.inr),(79,savedHeader),(80,savedDraw)]))
      (originalHistoryBitCfg (some .inspect)
        (originalHistoryBitTapes [(22,answer.map steinerForestOriginalHistoryBitSymbol),(79,savedHeader),(80,savedDraw)]))
      ((steinerUnaryForestOriginalCapacityReadClock h).eval query.length) := by
  let query := encodeSteinerUnaryForestOriginalCapacityRead h graph arrivals row column
  let answer := steinerUnaryForestOriginalCapacityReadAnswer h graph arrivals row column
  let result := answer.map steinerForestOriginalCapacityReadSymbol
  let passive := originalHistoryBitTapes [(79,savedHeader),(80,savedDraw)]
  have spare (slot : Fin 79) : passive (originalHistoryBitReadSlots slot) = [] := by
    have bound : (originalHistoryBitReadSlots slot).val < 79 := slot.isLt
    have outHeader : originalHistoryBitReadSlots slot ≠ 79 := by
      intro eq; rw [eq] at bound; exact (by decide : ¬(79 : Fin 82).val < 79) bound
    have outDraw : originalHistoryBitReadSlots slot ≠ 80 := by
      intro eq; rw [eq] at bound; exact (by decide : ¬(80 : Fin 82).val < 79) bound
    simp [passive,originalHistoryBitTapes,Function.update_of_ne,outHeader,outDraw]
  have first := StackIndexEmbedding.mountedReturn_mappedSingleton originalHistoryBitReadSlots originalHistoryBitReadTag
    .inspect passive spare (initList OriginalHistoryBitRead query) 45 query (.query OriginalHistoryBitRead.main)
    originalHistoryBitInitial rfl rfl (fun _ => rfl)
  have last := StackIndexEmbedding.mountedReturn_mappedSingleton originalHistoryBitReadSlots originalHistoryBitReadTag
    .inspect passive spare (haltList OriginalHistoryBitRead result) 22 result .inspect originalHistoryBitInitial
    rfl rfl (fun _ => rfl)
  have child : TM2OutputsInTime OriginalHistoryBitRead query (some result)
      ((steinerUnaryForestOriginalCapacityReadClock h).eval query.length) :=
    steinerUnaryForestOriginalCapacityReadMachine_run h graph arrivals row column
  have run := StackIndexEmbedding.mountedReturn_run originalHistoryBitReadSlots originalHistoryBitReadTag
    .inspect passive (base := OriginalHistoryBitRead.m) (host := originalHistoryBitProgram) (fun _ => rfl) child
  rw [first,last] at run
  change OriginalHistoryBitRun (originalHistoryBitCfg (some (.query OriginalHistoryBitRead.main))
    (originalHistoryBitTapes [(45,query.map Sum.inr),(79,savedHeader),(80,savedDraw)]))
    (originalHistoryBitCfg (some .inspect) (originalHistoryBitTapes [(22,result.map (Sum.inr (α := Bool))),(79,savedHeader),(80,savedDraw)]))
    ((steinerUnaryForestOriginalCapacityReadClock h).eval query.length) at run
  have reply : result.map (Sum.inr (α := Bool)) = answer.map steinerForestOriginalHistoryBitSymbol := by
    change (answer.map steinerForestOriginalCapacityReadSymbol).map (Sum.inr (α := Bool)) = _
    rw [List.map_map]
    rfl
  rw [reply] at run
  exact run

private def originalHistoryBitInspectPresent (first : OriginalHistoryBitSymbol) (rest header draw : List OriginalHistoryBitSymbol) :
    OriginalHistoryBitRun
      (originalHistoryBitCfg (some .inspect) (originalHistoryBitTapes [(22,first::rest),(79,header),(80,draw)]))
      (originalHistoryBitCfg (some (.move .saveCell)) (originalHistoryBitTapes [(22,first::rest),(79,header),(80,draw)])) 1 := by
  apply originalHistoryBitOne
  let before := originalHistoryBitTapes [(22,first::rest),(79,header),(80,draw)]
  change some (TM2.stepAux (originalHistoryBitProgram .inspect) originalHistoryBitInitial before) = _
  have current : before 22 = first::rest := rfl
  rw [originalHistoryBitProgram,TM2.stepAux,current,List.head?_cons,List.tail_cons]
  change some (originalHistoryBitCfg (some (.move .saveCell))
    (Function.update (Function.update before 22 rest) 22 (first::(Function.update before 22 rest) 22))) = _
  rw [Function.update_self,Function.update_idem,← current,Function.update_eq_self]
  rfl

private def originalHistoryBitInspectMissing (header draw : List OriginalHistoryBitSymbol) :
    OriginalHistoryBitRun
      (originalHistoryBitCfg (some .inspect) (originalHistoryBitTapes [(22,[]),(79,header),(80,draw)]))
      (originalHistoryBitCfg (some .erase) (originalHistoryBitTapes [(79,header),(80,draw)])) 1 := by
  apply originalHistoryBitOne
  let before := originalHistoryBitTapes [(22,[]),(79,header),(80,draw)]
  change some (TM2.stepAux (originalHistoryBitProgram .inspect) originalHistoryBitInitial before) = _
  have current : before 22 = [] := rfl
  rw [originalHistoryBitProgram,TM2.stepAux,current]
  change some (originalHistoryBitCfg (some .erase) (Function.update before 22 [])) = _
  have clean : Function.update before 22 [] = originalHistoryBitTapes [(79,header),(80,draw)] := by
    funext slot
    by_cases live : slot = 22
    · subst slot; rfl
    · simp [before,originalHistoryBitTapes,Function.update_of_ne,live]
  rw [clean]

private noncomputable def originalHistoryBitEraseRun (header draw : List OriginalHistoryBitSymbol) :
    OriginalHistoryBitRun (originalHistoryBitCfg (some .erase) (originalHistoryBitTapes [(79,header),(80,draw)]))
      (haltList steinerUnaryForestOriginalHistoryBitStepMachine []) (header.length+draw.length+2) := by
  let active : Fin 2 → List OriginalHistoryBitSymbol := fun i => if i = 0 then header else draw
  let empty : OriginalHistoryBitTapes := fun _ => []
  let stamp : List OriginalHistoryBitSymbol := [Sum.inl false]
  let first : TM2.Cfg (fun _ : Fin 2 => OriginalHistoryBitSymbol) Unit (Option OriginalHistoryBitSymbol) :=
    ⟨some (),none,active⟩
  let last : TM2.Cfg (fun _ : Fin 2 => OriginalHistoryBitSymbol) Unit (Option OriginalHistoryBitSymbol) :=
    ⟨none,none,Function.update (fun _ => []) 0 stamp⟩
  let base : Unit → StackMachineTag.Program (Fin 2) OriginalHistoryBitSymbol Unit (Option OriginalHistoryBitSymbol) :=
    fun _ => originalHistoryBitErase.code
  have start : StackIndexEmbedding.mountedReturn originalHistoryBitEraseSlots originalHistoryBitEraseTag .finishMissing empty first =
      originalHistoryBitCfg (some .erase) (originalHistoryBitTapes [(79,header),(80,draw)]) := by
    apply congrArg (TM2.Cfg.mk (some OriginalHistoryBitLabel.erase) originalHistoryBitInitial)
    funext slot
    change StackIndexEmbedding.tapesAt originalHistoryBitEraseSlots (fun i => (active i).map id) empty slot = _
    by_cases used : ∃ i, originalHistoryBitEraseSlots i = slot
    · obtain ⟨i,rfl⟩ := used
      rw [StackIndexEmbedding.tapesAt_image,List.map_id]
      fin_cases i <;> rfl
    · have notHeader : slot ≠ 79 := fun h => used ⟨0,h.symm⟩
      have notDraw : slot ≠ 80 := fun h => used ⟨1,h.symm⟩
      rw [StackIndexEmbedding.tapesAt_extra _ _ _ (fun i h => used ⟨i,h⟩)]
      simp [empty,originalHistoryBitTapes,Function.update_of_ne,notHeader,notDraw]
  have spare (i : Fin 2) : empty (originalHistoryBitEraseSlots i) = [] := rfl
  have finish := StackIndexEmbedding.mountedReturn_singleton originalHistoryBitEraseSlots originalHistoryBitEraseTag .finishMissing
    empty spare rfl last 0 stamp .finishMissing originalHistoryBitInitial rfl rfl (by
      intro slot
      by_cases active : slot = 0
      · subst slot; rfl
      · simp [last,Function.update_of_ne,active])
  have child : EvalsToInTime (TM2.step base) first (some last) (StackTapeDrain.mass active+1) :=
    originalHistoryBitErase.run (host := base) rfl active
  have run := StackIndexEmbedding.mountedReturn_run originalHistoryBitEraseSlots originalHistoryBitEraseTag .finishMissing empty
    (base := base) (host := originalHistoryBitProgram) (fun _ => rfl) child
  rw [start,finish] at run
  have mass : StackTapeDrain.mass active = header.length+draw.length := by
    rw [StackTapeDrain.mass,Fin.sum_univ_two]
    rfl
  rw [mass] at run
  have halt : OriginalHistoryBitRun (originalHistoryBitCfg (some .finishMissing) (originalHistoryBitTapes [(79,stamp)]))
      (haltList steinerUnaryForestOriginalHistoryBitStepMachine []) 1 := by
    apply originalHistoryBitOne
    change some (TM2.stepAux (originalHistoryBitProgram .finishMissing) originalHistoryBitInitial
      (originalHistoryBitTapes [(79,stamp)])) = _
    apply congrArg some
    apply congrArg (TM2.Cfg.mk none originalHistoryBitInitial)
    funext slot
    by_cases wasHere : slot = 79
    · subst slot; rfl
    · by_cases output : slot = 6
      · subst slot; rfl
      · simp [originalHistoryBitTapes,Function.update_of_ne,wasHere,steinerUnaryForestOriginalHistoryBitStepMachine,output]
  have joined := originalHistoryBitThen (x := header.length+draw.length+1) run halt
  simpa only [Nat.add_assoc] using joined

private def originalHistoryBitCapacityWord (capacity : List Bool) : List OriginalHistoryBitSymbol :=
  (none::capacity.map some).map steinerForestOriginalHistoryBitSymbol

private theorem originalHistoryBitPacked_parts (state : SteinerForestOriginalHistoryInput) (capacity : List Bool) :
    (encodeSteinerUnaryForestHistoryBitStep (originalHistoryBitChildInput state capacity)).map steinerForestOriginalHistoryBitSymbol =
      originalHistoryBitField (originalHistoryBitHeader state)++
        (originalHistoryBitCapacityWord capacity++steinerForestOriginalHistoryBitSymbol none::originalHistoryBitField state.draw) := by
  change (((originalHistoryBitHeader state).map some)++none::(capacity.map some++none::state.draw.map some)).map
    steinerForestOriginalHistoryBitSymbol = _
  simp only [originalHistoryBitField,originalHistoryBitCapacityWord,List.map_append,List.map_cons,List.map_map,List.cons_append]

private def originalHistoryBitPackRun (state : SteinerForestOriginalHistoryInput) (capacity : List Bool) :
    let header := originalHistoryBitField (originalHistoryBitHeader state)
    let draw := originalHistoryBitField state.draw
    let reply := originalHistoryBitCapacityWord capacity
    let packed := (encodeSteinerUnaryForestHistoryBitStep (originalHistoryBitChildInput state capacity)).map steinerForestOriginalHistoryBitSymbol
    OriginalHistoryBitRun (originalHistoryBitCfg (some .inspect)
      (originalHistoryBitTapes [(22,reply),(79,header.reverse),(80,draw.reverse)]))
      (originalHistoryBitCfg (some (.step OriginalHistoryBitStep.main)) (originalHistoryBitTapes [(22,packed)]))
      (header.length+draw.length+2*reply.length+5) := by
  let header := originalHistoryBitField (originalHistoryBitHeader state)
  let draw := originalHistoryBitField state.draw
  let reply := originalHistoryBitCapacityWord capacity
  let packed := (encodeSteinerUnaryForestHistoryBitStep (originalHistoryBitChildInput state capacity)).map steinerForestOriginalHistoryBitSymbol
  let before := originalHistoryBitTapes [(22,reply),(79,header.reverse),(80,draw.reverse)]
  let archived := originalHistoryBitTapes [(79,header.reverse),(80,draw.reverse),(81,reply.reverse)]
  let withDraw := originalHistoryBitTapes [(22,steinerForestOriginalHistoryBitSymbol none::draw),(79,header.reverse),(81,reply.reverse)]
  let withCell := originalHistoryBitTapes [(22,reply++steinerForestOriginalHistoryBitSymbol none::draw),(79,header.reverse)]
  let ready := originalHistoryBitTapes [(22,packed)]
  let saveCell := originalHistoryBitTransfer .saveCell
  let restoreDraw := originalHistoryBitTransfer .restoreDraw
  let restoreCell := originalHistoryBitTransfer .restoreCell
  let restoreHeader := originalHistoryBitTransfer .restoreHeader
  have inspect : OriginalHistoryBitRun (originalHistoryBitCfg (some .inspect) before)
      (originalHistoryBitCfg (some (.move .saveCell)) before) 1 := by
    have shape : reply = steinerForestOriginalHistoryBitSymbol none::originalHistoryBitField capacity := by
      simp only [reply,originalHistoryBitCapacityWord,originalHistoryBitField,List.map_cons,List.map_map]
    unfold before
    rw [shape]
    exact originalHistoryBitInspectPresent (steinerForestOriginalHistoryBitSymbol none) (originalHistoryBitField capacity)
      header.reverse draw.reverse
  have saved : saveCell.afterTapes reply [] before = archived := by
    change Function.update (Function.update before (81 : Fin 82) ([]++reply.reverse++before 81)) 22 [] = _
    have vacant : before 81 = [] := rfl
    rw [vacant,List.nil_append,List.append_nil]
    unfold before archived
    funext slot
    by_cases live : slot = 22
    · subst slot; rfl
    · by_cases h : slot = 79
      · subst slot; rfl
      · by_cases d : slot = 80
        · subst slot; rfl
        · by_cases cell : slot = 81
          · subst slot; rfl
          · simp [originalHistoryBitTapes,Function.update_of_ne,live,h,d,cell]
  have drawShape : restoreDraw.afterTapes draw.reverse [] archived = withDraw := by
    change Function.update (Function.update archived (22 : Fin 82)
      ([steinerForestOriginalHistoryBitSymbol none]++draw.reverse.reverse++archived 22)) 80 [] = _
    have vacant : archived 22 = [] := rfl
    rw [vacant,List.reverse_reverse,List.append_nil]
    unfold archived withDraw
    funext slot
    by_cases live : slot = 22
    · subst slot; rfl
    · by_cases h : slot = 79
      · subst slot; rfl
      · by_cases d : slot = 80
        · subst slot; rfl
        · by_cases cell : slot = 81
          · subst slot; rfl
          · simp [originalHistoryBitTapes,Function.update_of_ne,live,h,d,cell]
  have cellShape : restoreCell.afterTapes reply.reverse [] withDraw = withCell := by
    change Function.update (Function.update withDraw (22 : Fin 82) ([]++reply.reverse.reverse++withDraw 22)) 81 [] = _
    have existing : withDraw 22 = steinerForestOriginalHistoryBitSymbol none::draw := rfl
    rw [existing,List.reverse_reverse,List.nil_append]
    unfold withDraw withCell
    funext slot
    by_cases live : slot = 22
    · subst slot; rfl
    · by_cases h : slot = 79
      · subst slot; rfl
      · by_cases cell : slot = 81
        · subst slot; rfl
        · simp [originalHistoryBitTapes,Function.update_of_ne,live,h,cell]
  have headerShape : restoreHeader.afterTapes header.reverse [] withCell = ready := by
    change Function.update (Function.update withCell (22 : Fin 82) ([]++header.reverse.reverse++withCell 22)) 79 [] = _
    have existing : withCell 22 = reply++steinerForestOriginalHistoryBitSymbol none::draw := rfl
    rw [existing,List.reverse_reverse,List.nil_append,← originalHistoryBitPacked_parts state capacity]
    unfold withCell ready
    funext slot
    by_cases live : slot = 22
    · subst slot; rfl
    · by_cases h : slot = 79
      · subst slot; rfl
      · simp [originalHistoryBitTapes,Function.update_of_ne,live,h]
  have first := originalHistoryBitMoveAll saveCell rfl reply before archived rfl rfl saved rfl
  have second := originalHistoryBitMoveAll restoreDraw rfl draw.reverse archived withDraw rfl rfl drawShape rfl
  have third := originalHistoryBitMoveAll restoreCell rfl reply.reverse withDraw withCell rfl rfl cellShape rfl
  have fourth := originalHistoryBitMoveAll restoreHeader rfl header.reverse withCell ready rfl rfl headerShape rfl
  have run := originalHistoryBitThen (originalHistoryBitThen (originalHistoryBitThen (originalHistoryBitThen inspect first) second)
    third) fourth
  refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
  change 1+(reply.length+1)+(draw.reverse.length+1)+(reply.reverse.length+1)+(header.reverse.length+1) ≤
    header.length+draw.length+2*reply.length+5
  simp only [List.length_reverse]
  omega

private noncomputable def originalHistoryBitStepRun (state : SteinerForestOriginalHistoryInput) (capacity : List Bool) :
    let packed := encodeSteinerUnaryForestHistoryBitStep (originalHistoryBitChildInput state capacity)
    let answer := steinerUnaryForestHistoryBitStepAnswer (originalHistoryBitChildInput state capacity)
    OriginalHistoryBitRun (originalHistoryBitCfg (some (.step OriginalHistoryBitStep.main))
      (originalHistoryBitTapes [(22,packed.map steinerForestOriginalHistoryBitSymbol)]))
      (originalHistoryBitCfg (some .finish)
        (originalHistoryBitTapes [(6,answer.map steinerForestOriginalHistoryBitSymbol)])) (9*packed.length+10) := by
  let childInput := originalHistoryBitChildInput state capacity
  let packed := encodeSteinerUnaryForestHistoryBitStep childInput
  let answer := steinerUnaryForestHistoryBitStepAnswer childInput
  let passive := originalHistoryBitTapes []
  have spare (slot : Fin 10) : passive (originalHistoryBitStepSlots slot) = [] := rfl
  have first := StackIndexEmbedding.mountedReturn_mappedSingleton originalHistoryBitStepSlots originalHistoryBitStepTag
    .finish passive spare (initList OriginalHistoryBitStep packed) 0 packed (.step OriginalHistoryBitStep.main)
    originalHistoryBitInitial rfl rfl (fun _ => rfl)
  have last := StackIndexEmbedding.mountedReturn_mappedSingleton originalHistoryBitStepSlots originalHistoryBitStepTag
    .finish passive spare (haltList OriginalHistoryBitStep answer) 6 answer .finish originalHistoryBitInitial rfl rfl (fun _ => rfl)
  have child : TM2OutputsInTime OriginalHistoryBitStep packed (some answer) (9*packed.length+10) :=
    steinerUnaryForestHistoryBitStepMachine_run childInput
  have run := StackIndexEmbedding.mountedReturn_run originalHistoryBitStepSlots originalHistoryBitStepTag .finish passive
    (base := OriginalHistoryBitStep.m) (host := originalHistoryBitProgram) (fun _ => rfl) child
  rw [first,last] at run
  exact run

private def originalHistoryBitFinish (word : List OriginalHistoryBitSymbol) :
    OriginalHistoryBitRun (originalHistoryBitCfg (some .finish) (originalHistoryBitTapes [(6,word)]))
      (haltList steinerUnaryForestOriginalHistoryBitStepMachine word) 1 := by
  apply originalHistoryBitOne
  change some (originalHistoryBitCfg none (originalHistoryBitTapes [(6,word)])) = _
  apply congrArg some
  apply congrArg (TM2.Cfg.mk none originalHistoryBitInitial)
  funext slot
  by_cases active : slot = 6
  · subst slot; rfl
  · simp [originalHistoryBitTapes,active]

private theorem originalHistoryBitPackedLength (state : SteinerForestOriginalHistoryInput) (capacity : List Bool) :
    (encodeSteinerUnaryForestHistoryBitStep (originalHistoryBitChildInput state capacity)).length =
      (originalHistoryBitField (originalHistoryBitHeader state)).length+(originalHistoryBitField state.draw).length+
        (originalHistoryBitCapacityWord capacity).length+1 := by
  have shape := congrArg List.length (originalHistoryBitPacked_parts state capacity)
  simp only [List.length_map,List.length_append,List.length_cons] at shape
  omega

private def originalHistoryBitReadCell {n : ℕ} (h : ℕ) (graph arrivals : List (Fin n × Fin n))
    (row column : ℕ) : Option (List Bool) :=
  (steinerForestIntrinsicCapacityCells graph.toFinset h arrivals)[column+(steinerForestNetworkSize n h)*row]?

private theorem originalHistoryBitReadReply {n : ℕ} (h : ℕ) (graph arrivals : List (Fin n × Fin n)) (row column : ℕ) :
    steinerUnaryForestOriginalCapacityReadAnswer h graph arrivals row column =
      encodeSteinerUnaryBitWordLookupOutput (originalHistoryBitReadCell h graph arrivals row column) := rfl

private noncomputable def originalHistoryBitPostRun {n : ℕ} (h : ℕ) (graph arrivals : List (Fin n × Fin n))
    (row column : ℕ) (state : SteinerForestOriginalHistoryInput) :
    let reply := (steinerUnaryForestOriginalCapacityReadAnswer h graph arrivals row column).map steinerForestOriginalHistoryBitSymbol
    let header := originalHistoryBitField (originalHistoryBitHeader state)
    let draw := originalHistoryBitField state.draw
    let output := (steinerUnaryForestOriginalHistoryBitStepAnswer h graph arrivals row column state).map steinerForestOriginalHistoryBitSymbol
    OriginalHistoryBitRun (originalHistoryBitCfg (some .inspect)
      (originalHistoryBitTapes [(22,reply),(79,header.reverse),(80,draw.reverse)]))
      (haltList steinerUnaryForestOriginalHistoryBitStepMachine output)
      (10*(header.length+draw.length)+11*reply.length+26) := by
  let reply := (steinerUnaryForestOriginalCapacityReadAnswer h graph arrivals row column).map steinerForestOriginalHistoryBitSymbol
  let header := originalHistoryBitField (originalHistoryBitHeader state)
  let draw := originalHistoryBitField state.draw
  let output := (steinerUnaryForestOriginalHistoryBitStepAnswer h graph arrivals row column state).map steinerForestOriginalHistoryBitSymbol
  have read := originalHistoryBitReadReply h graph arrivals row column
  change OriginalHistoryBitRun (originalHistoryBitCfg (some .inspect)
    (originalHistoryBitTapes [(22,reply),(79,header.reverse),(80,draw.reverse)]))
    (haltList steinerUnaryForestOriginalHistoryBitStepMachine output)
    (10*(header.length+draw.length)+11*reply.length+26)
  cases got : originalHistoryBitReadCell h graph arrivals row column with
  | none =>
    rw [got] at read
    have empty : steinerUnaryForestOriginalCapacityReadAnswer h graph arrivals row column = [] := read
    have clean : reply = [] := by simp only [reply,empty,List.map_nil]
    have answer : output = [] := by simp only [output,steinerUnaryForestOriginalHistoryBitStepAnswer,empty,List.map_nil]
    rw [clean,answer]
    have inspected := originalHistoryBitInspectMissing header.reverse draw.reverse
    have erased := originalHistoryBitEraseRun header.reverse draw.reverse
    have run := originalHistoryBitThen inspected erased
    refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
    change 1+(header.reverse.length+draw.reverse.length+2) ≤ 10*(header.length+draw.length)+11*([].length)+26
    simp only [List.length_reverse,List.length_nil]
    omega
  | some capacity =>
    rw [got] at read
    have present : steinerUnaryForestOriginalCapacityReadAnswer h graph arrivals row column = none::capacity.map some := read
    have replyShape : reply = originalHistoryBitCapacityWord capacity :=
      congrArg (List.map steinerForestOriginalHistoryBitSymbol) present
    have answer : output = (steinerUnaryForestHistoryBitStepAnswer (originalHistoryBitChildInput state capacity)).map
        steinerForestOriginalHistoryBitSymbol :=
      congrArg (List.map steinerForestOriginalHistoryBitSymbol)
        (originalHistoryBitAnswer_present h graph arrivals row column state capacity present)
    rw [replyShape,answer]
    have packed := originalHistoryBitPackRun state capacity
    have step := originalHistoryBitStepRun state capacity
    have run := originalHistoryBitThen (originalHistoryBitThen packed step) (originalHistoryBitFinish _)
    refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
    change header.length+draw.length+2*(originalHistoryBitCapacityWord capacity).length+5+
      (9*(encodeSteinerUnaryForestHistoryBitStep (originalHistoryBitChildInput state capacity)).length+10)+1 ≤ _
    rw [originalHistoryBitPackedLength]
    change header.length+draw.length+2*(originalHistoryBitCapacityWord capacity).length+5+
      (9*(header.length+draw.length+(originalHistoryBitCapacityWord capacity).length+1)+10)+1 ≤
      10*(header.length+draw.length)+11*(originalHistoryBitCapacityWord capacity).length+26
    omega

private theorem originalHistoryBitPoly_mono (p : Polynomial ℕ) : Monotone p.eval := by
  intro small big order
  change p.eval small ≤ p.eval big
  rw [Polynomial.eval_eq_sum_range,Polynomial.eval_eq_sum_range]
  exact Finset.sum_le_sum (fun _ _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left order _))

private theorem originalHistoryBitInputParts {n : ℕ} (h : ℕ) (graph arrivals : List (Fin n × Fin n)) (row column : ℕ)
    (state : SteinerForestOriginalHistoryInput) :
    (encodeSteinerUnaryForestOriginalHistoryBitStep h graph arrivals row column state).length =
      (originalHistoryBitField (originalHistoryBitHeader state)).length+(originalHistoryBitField state.draw).length+2+
        (encodeSteinerUnaryForestOriginalCapacityRead h graph arrivals row column).length := by
  simp only [encodeSteinerUnaryForestOriginalHistoryBitStep,List.length_append,List.length_cons,List.length_map]
  omega

/-- The original input and the retained capacity word bound the next history result. -/
noncomputable def steinerUnaryForestOriginalHistoryBitStepFrame (h : ℕ) : Polynomial ℕ :=
  steinerUnaryForestOriginalCapacityReadFrame h+Polynomial.X+Polynomial.C 1

theorem steinerUnaryForestOriginalHistoryBitStepAnswer_length_le {n : ℕ} (h : ℕ)
    (graph arrivals : List (Fin n × Fin n)) (row column : ℕ) (state : SteinerForestOriginalHistoryInput) :
    (steinerUnaryForestOriginalHistoryBitStepAnswer h graph arrivals row column state).length ≤
      (steinerUnaryForestOriginalHistoryBitStepFrame h).eval
        (encodeSteinerUnaryForestOriginalHistoryBitStep h graph arrivals row column state).length := by
  let raw := encodeSteinerUnaryForestOriginalHistoryBitStep h graph arrivals row column state
  let query := encodeSteinerUnaryForestOriginalCapacityRead h graph arrivals row column
  let header := originalHistoryBitField (originalHistoryBitHeader state)
  let draw := originalHistoryBitField state.draw
  let reply := steinerUnaryForestOriginalCapacityReadAnswer h graph arrivals row column
  have shape : raw.length = header.length+draw.length+2+query.length := originalHistoryBitInputParts h graph arrivals row column state
  have queryFits : query.length ≤ raw.length := by omega
  have replyFits : reply.length ≤ (steinerUnaryForestOriginalCapacityReadFrame h).eval query.length :=
    steinerUnaryForestOriginalCapacityReadAnswer_length_le h graph arrivals row column
  have replyBound : reply.length ≤ (steinerUnaryForestOriginalCapacityReadFrame h).eval raw.length :=
    replyFits.trans (originalHistoryBitPoly_mono _ queryFits)
  have read := originalHistoryBitReadReply h graph arrivals row column
  cases got : originalHistoryBitReadCell h graph arrivals row column with
  | none =>
    rw [got] at read
    simp only [steinerUnaryForestOriginalHistoryBitStepAnswer,read,encodeSteinerUnaryBitWordLookupOutput,List.length_nil,Nat.zero_le]
  | some capacity =>
    rw [got] at read
    have present : steinerUnaryForestOriginalCapacityReadAnswer h graph arrivals row column = none::capacity.map some := read
    rw [originalHistoryBitAnswer_present h graph arrivals row column state capacity present]
    apply (steinerUnaryForestHistoryBitStepAnswer_length_le _).trans
    rw [originalHistoryBitPackedLength]
    have len : (originalHistoryBitCapacityWord capacity).length = reply.length := by
      rw [show reply = none::capacity.map some from present,originalHistoryBitCapacityWord,List.length_map]
    change header.length+draw.length+(originalHistoryBitCapacityWord capacity).length+1 ≤
      (steinerUnaryForestOriginalHistoryBitStepFrame h).eval raw.length
    rw [len]
    simp only [steinerUnaryForestOriginalHistoryBitStepFrame,Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_C]
    omega

/-- Query execution and the subsequent binary history test have one fixed-height polynomial clock. -/
noncomputable def steinerUnaryForestOriginalHistoryBitStepClock (h : ℕ) : Polynomial ℕ :=
  steinerUnaryForestOriginalCapacityReadClock h+Polynomial.C 11*Polynomial.X+
    Polynomial.C 11*steinerUnaryForestOriginalCapacityReadFrame h+Polynomial.C 28

/-- Read the selected original-trace cell and run the native cutoff test on its live binary word. -/
noncomputable def steinerUnaryForestOriginalHistoryBitStepMachine_run {n : ℕ} (h : ℕ) (graph arrivals : List (Fin n × Fin n))
    (row column : ℕ) (state : SteinerForestOriginalHistoryInput) :
    let raw := encodeSteinerUnaryForestOriginalHistoryBitStep h graph arrivals row column state
    TM2OutputsInTime steinerUnaryForestOriginalHistoryBitStepMachine raw
      (some ((steinerUnaryForestOriginalHistoryBitStepAnswer h graph arrivals row column state).map steinerForestOriginalHistoryBitSymbol))
      ((steinerUnaryForestOriginalHistoryBitStepClock h).eval raw.length) := by
  let raw := encodeSteinerUnaryForestOriginalHistoryBitStep h graph arrivals row column state
  let query := encodeSteinerUnaryForestOriginalCapacityRead h graph arrivals row column
  let header := originalHistoryBitField (originalHistoryBitHeader state)
  let draw := originalHistoryBitField state.draw
  let reply := (steinerUnaryForestOriginalCapacityReadAnswer h graph arrivals row column).map steinerForestOriginalHistoryBitSymbol
  let output := (steinerUnaryForestOriginalHistoryBitStepAnswer h graph arrivals row column state).map steinerForestOriginalHistoryBitSymbol
  have saved := originalHistoryBitSave h graph arrivals row column state
  have read := originalHistoryBitQueryRun h graph arrivals row column header.reverse draw.reverse
  have post := originalHistoryBitPostRun h graph arrivals row column state
  have run := originalHistoryBitThen (originalHistoryBitThen saved read) post
  have initial : initList steinerUnaryForestOriginalHistoryBitStepMachine raw =
      originalHistoryBitCfg (some (.move .saveHeader)) (originalHistoryBitTapes [(45,raw)]) := by
    apply congrArg (TM2.Cfg.mk (some (OriginalHistoryBitLabel.move .saveHeader)) originalHistoryBitInitial)
    funext slot
    by_cases live : slot = 45
    · subst slot; rfl
    · simp [originalHistoryBitTapes,live]
  change EvalsToInTime _ (initList steinerUnaryForestOriginalHistoryBitStepMachine raw) (some (haltList _ output)) _
  rw [initial]
  refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
  have shape : raw.length = header.length+draw.length+2+query.length := originalHistoryBitInputParts h graph arrivals row column state
  have queryFits : query.length ≤ raw.length := by omega
  have queryTime : (steinerUnaryForestOriginalCapacityReadClock h).eval query.length ≤
      (steinerUnaryForestOriginalCapacityReadClock h).eval raw.length := originalHistoryBitPoly_mono _ queryFits
  have replyFits : reply.length ≤ (steinerUnaryForestOriginalCapacityReadFrame h).eval query.length := by
    simpa only [reply,List.length_map] using steinerUnaryForestOriginalCapacityReadAnswer_length_le h graph arrivals row column
  have frame : reply.length ≤ (steinerUnaryForestOriginalCapacityReadFrame h).eval raw.length :=
    replyFits.trans (originalHistoryBitPoly_mono _ queryFits)
  change header.length+draw.length+2+(steinerUnaryForestOriginalCapacityReadClock h).eval query.length+
    (10*(header.length+draw.length)+11*reply.length+26) ≤ (steinerUnaryForestOriginalHistoryBitStepClock h).eval raw.length
  simp only [steinerUnaryForestOriginalHistoryBitStepClock,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_C]
  omega

noncomputable def steinerUnaryForestOriginalHistoryBitStepMachine_polytime (h : ℕ) :
    TM2ComputableInPolyTime
      (fun input : Σ n : ℕ, List (Fin n × Fin n) × List (Fin n × Fin n) × ℕ × ℕ × SteinerForestOriginalHistoryInput =>
        encodeSteinerUnaryForestOriginalHistoryBitStep h input.2.1 input.2.2.1 input.2.2.2.1 input.2.2.2.2.1 input.2.2.2.2.2)
      id (fun input =>
        (steinerUnaryForestOriginalHistoryBitStepAnswer h input.2.1 input.2.2.1 input.2.2.2.1 input.2.2.2.2.1 input.2.2.2.2.2).map
          steinerForestOriginalHistoryBitSymbol) where
  tm := steinerUnaryForestOriginalHistoryBitStepMachine
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time := steinerUnaryForestOriginalHistoryBitStepClock h
  outputsFun input := by
    simpa only [Equiv.refl,id_eq,List.map_id_fun] using
      steinerUnaryForestOriginalHistoryBitStepMachine_run h input.2.1 input.2.2.1 input.2.2.2.1 input.2.2.2.2.1 input.2.2.2.2.2

end OnlineReachabilityPreservers
