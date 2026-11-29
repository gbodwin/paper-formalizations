import Mathlib.Data.Fin.VecNotation
import OnlineReachabilityPreservers.SteinerForestHistoryBitScan
import OnlineReachabilityPreservers.SteinerStackWordCopy
import OnlineReachabilityPreservers.SteinerUnaryForestHistoryBitStepMachine

/-! Reuse the exact binary history step across a supplied sequence of word pairs. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev HistoryBitScanSymbol := Unit ⊕ Option Bool
private def historyBitScanBoundary : HistoryBitScanSymbol := Sum.inl ()
private def historyBitScanWire (word : Option Bool) : HistoryBitScanSymbol := Sum.inr word
private abbrev historyBitScanTallies (n : ℕ) := List.replicate n (historyBitScanWire (some true))

/-- The two fixed unary operands are reused across the full history. -/
def steinerUnaryForestHistoryBitScanHeader (sampleTier tier : ℕ) : List (Unit ⊕ Option Bool) :=
  (encodeSteinerUnaryFactorProduct [sampleTier,tier]).map (historyBitScanWire ∘ some)

private def historyBitScanRow (words : List Bool × List Bool) : List HistoryBitScanSymbol :=
  (words.1.map some++none::words.2.map some).map historyBitScanWire

/-- Each capacity-and-draw record has its own outer delimiter. -/
def encodeSteinerUnaryForestHistoryBitScanRows (rows : List (List Bool × List Bool)) : List (Unit ⊕ Option Bool) :=
  rows.flatMap fun words => historyBitScanRow words++[historyBitScanBoundary]

/-- The initial decision, shared operands, and current parent code precede the history. -/
def encodeSteinerUnaryForestHistoryBitScan (sampleTier tier : ℕ) (state : ℕ × Bool)
    (rows : List (List Bool × List Bool)) : List (Unit ⊕ Option Bool) :=
  historyBitScanWire (some state.2)::
    (steinerUnaryForestHistoryBitScanHeader sampleTier tier++historyBitScanBoundary::
      (historyBitScanTallies state.1++historyBitScanBoundary::encodeSteinerUnaryForestHistoryBitScanRows rows))

/-- The final joint decision followed by the remaining minimum code. -/
def steinerUnaryForestHistoryBitScanAnswer (sampleTier tier : ℕ) (state : ℕ × Bool)
    (rows : List (List Bool × List Bool)) : List (Unit ⊕ Option Bool) :=
  let answer := steinerForestHistoryBitScan sampleTier tier state rows
  historyBitScanWire (some answer.2)::historyBitScanTallies answer.1

/-- For the original trace's history words, the result carries the exact leg decision and minimum. -/
theorem steinerUnaryForestHistoryBitScanAnswer_original {n : ℕ} (h : ℕ)
    (graph arrivals : List (Fin n × Fin n)) (root : Fin n) (side : Bool) (node : HeightNode (Fin n) h)
    (tier : Fin ((forestScale graph.toFinset h).log2+1))
    (sample : ForestRootSample (Fin n) h (forestScale graph.toFinset h)) :
    let G := graph.toFinset
    let scale := forestScale G h
    let charges := (forestFractionalRun G h arrivals).1
    let clipped := fun v => min (forestLegUnits G charges scale root side v) scale
    steinerUnaryForestHistoryBitScanAnswer (scale.log2+1) tier.val (tier.val+1,true)
      (steinerForestHistoryBitRows node (steinerForestOriginalLegCapacityWord h graph arrivals root side)
        (fun v => (sample.2 side v).val.bits)) =
      Sum.inr (some (decide (forestLegSelected G charges scale root tier sample side node))) ::
        List.replicate (steinerHistoryCapacityWidth tier.val clipped node) (Sum.inr (some true)) := by
  change historyBitScanWire (some (steinerForestOriginalHistoryBitScan h graph arrivals root side node tier sample).2) ::
    historyBitScanTallies (steinerForestOriginalHistoryBitScan h graph arrivals root side node tier sample).1 = _
  rw [steinerForestOriginalHistoryBitScan_refines]
  rfl

private abbrev HistoryBitScanChild := steinerUnaryForestHistoryBitStepMachine
private instance : Fintype HistoryBitScanChild.Λ := HistoryBitScanChild.ΛFin
private instance : Fintype HistoryBitScanChild.σ := HistoryBitScanChild.σFin

private inductive HistoryBitScanMove where
  | header | parent | readRow | feedRow | feedParent
  deriving DecidableEq

private instance : Fintype HistoryBitScanMove where
  elems := {.header,.parent,.readRow,.feedRow,.feedParent}
  complete := by intro part; cases part <;> simp

private inductive HistoryBitScanLabel where
  | start | peek (accepted : Bool) | move (part : HistoryBitScanMove) (accepted : Bool)
  | copy (accepted : Bool) | restore (accepted : Bool)
  | step (accepted : Bool) (label : HistoryBitScanChild.Λ) | take (accepted : Bool) | erase (accepted : Bool)
  deriving Fintype

private abbrev HistoryBitScanRegister := Option HistoryBitScanSymbol × HistoryBitScanChild.σ
private abbrev HistoryBitScanCode := StackMachineTag.Program (Fin 13) HistoryBitScanSymbol HistoryBitScanLabel HistoryBitScanRegister

private def historyBitScanRegister (seen : Option HistoryBitScanSymbol) : HistoryBitScanRegister :=
  (seen,HistoryBitScanChild.initialState)
private def historyBitScanInitial := historyBitScanRegister none

private def historyBitScanFlag : Option HistoryBitScanSymbol → Bool
  | some (Sum.inr (some flag)) => flag
  | _ => false

private def historyBitScanNext (label : HistoryBitScanLabel) : HistoryBitScanCode :=
  load (fun _ => historyBitScanInitial) (goto fun _ => label)

private def historyBitScanPop (port : Fin 13) (after : HistoryBitScanCode) : HistoryBitScanCode :=
  pop port (fun _ => historyBitScanRegister) after

private def historyBitScanChildSlots : Fin 10 ↪ Fin 13 :=
  (Fin.castLEEmb (by decide)).trans (Equiv.swap (0 : Fin 13) 11).toEmbedding

private def historyBitScanChildTag (accepted : Bool) : StackMachineTag (Option Bool) HistoryBitScanSymbol
    HistoryBitScanChild.Λ HistoryBitScanLabel HistoryBitScanChild.σ HistoryBitScanRegister where
  writeSymbol := historyBitScanWire
  readSymbol := Sum.getRight?
  writeLabel := .step accepted
  writeRegister r := (none,r)
  readRegister := Prod.snd
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def historyBitScanMove (source destination : Fin 13) (apart : source ≠ destination)
    (delimiter : Option HistoryBitScanSymbol) (inserted : List HistoryBitScanSymbol)
    (part : HistoryBitScanMove) (accepted : Bool) (after : HistoryBitScanLabel) :
    StackPrefixMove (Fin 13) HistoryBitScanSymbol HistoryBitScanLabel HistoryBitScanRegister where
  source := source
  destination := destination
  apart := apart
  delimiter := delimiter
  insert := inserted
  again := .move part accepted
  after := some after
  initial := historyBitScanInitial
  record := historyBitScanRegister
  read := Prod.fst
  read_record _ := rfl

private def historyBitScanTransfer (accepted : Bool) : HistoryBitScanMove →
    StackPrefixMove (Fin 13) HistoryBitScanSymbol HistoryBitScanLabel HistoryBitScanRegister
  | .header => historyBitScanMove 0 10 (by decide) (some historyBitScanBoundary) [] .header accepted (.move .parent accepted)
  | .parent => historyBitScanMove 0 6 (by decide) (some historyBitScanBoundary) [] .parent accepted (.peek accepted)
  | .readRow => historyBitScanMove 0 12 (by decide) (some historyBitScanBoundary) [] .readRow accepted (.move .feedRow accepted)
  | .feedRow => historyBitScanMove 12 11 (by decide) none [historyBitScanWire (some false),historyBitScanWire none] .feedRow
      accepted (.move .feedParent accepted)
  | .feedParent => historyBitScanMove 6 11 (by decide) none [] .feedParent accepted (.copy accepted)

private def historyBitScanCopy (accepted : Bool) : StackWordCopy (Fin 13) HistoryBitScanSymbol HistoryBitScanLabel HistoryBitScanRegister where
  source := 10
  scratch := 12
  destination := 11
  source_scratch := by decide
  source_destination := by decide
  scratch_destination := by decide
  scan := .copy accepted
  restore := .restore accepted
  after := some (.step accepted HistoryBitScanChild.main)
  initial := historyBitScanInitial
  record := historyBitScanRegister
  read := Prod.fst
  read_record _ := rfl

private def historyBitScanProgram : HistoryBitScanLabel → HistoryBitScanCode
  | .start => historyBitScanPop 0 (branch (fun r => historyBitScanFlag r.1)
      (historyBitScanNext (.move .header true)) (historyBitScanNext (.move .header false)))
  | .peek accepted => historyBitScanPop 0 (branch (fun r => r.1.isSome)
      (push 0 (fun r => r.1.getD historyBitScanBoundary) (historyBitScanNext (.move .readRow accepted)))
      (historyBitScanNext (.erase accepted)))
  | .move part accepted => (historyBitScanTransfer accepted part).code
  | .copy accepted => (historyBitScanCopy accepted).scanCode
  | .restore accepted => (historyBitScanCopy accepted).restorePart.code
  | .step accepted label => StackIndexEmbedding.statement historyBitScanChildSlots
      ((historyBitScanChildTag accepted).returningStatement (.take accepted) (HistoryBitScanChild.m label))
  | .take accepted => historyBitScanPop 6 (branch (fun r => accepted && historyBitScanFlag r.1)
      (historyBitScanNext (.peek true)) (historyBitScanNext (.peek false)))
  | .erase accepted => historyBitScanPop 10 (branch (fun r => r.1.isSome)
      (historyBitScanNext (.erase accepted))
      (push 6 (fun _ => historyBitScanWire (some accepted)) (load (fun _ => historyBitScanInitial) halt)))

/-- Reuse the fixed exponent and tier and carry the exact width and Boolean decision between rows. -/
abbrev steinerUnaryForestHistoryBitScanMachine : FinTM2 where
  K := Fin 13
  k₀ := 0
  k₁ := 6
  Γ _ := HistoryBitScanSymbol
  Λ := HistoryBitScanLabel
  σ := HistoryBitScanRegister
  m := historyBitScanProgram
  main := .start
  initialState := historyBitScanInitial

private def historyBitScanTapes (live parent shared child temp : List HistoryBitScanSymbol) : Fin 13 → List HistoryBitScanSymbol :=
  ![live,[],[],[],[],[],parent,[],[],[],shared,child,temp]

private def historyBitScanCfg (label : Option HistoryBitScanLabel) (tapes : Fin 13 → List HistoryBitScanSymbol) :
    steinerUnaryForestHistoryBitScanMachine.Cfg := ⟨label,historyBitScanInitial,tapes⟩

private abbrev HistoryBitScanRun (a b : steinerUnaryForestHistoryBitScanMachine.Cfg) (clock : ℕ) :=
  EvalsToInTime steinerUnaryForestHistoryBitScanMachine.step a (some b) clock
private def historyBitScanOne {a b : steinerUnaryForestHistoryBitScanMachine.Cfg}
    (move : steinerUnaryForestHistoryBitScanMachine.step a = some b) : HistoryBitScanRun a b 1 :=
  ⟨⟨1,move⟩,le_rfl⟩
private def historyBitScanThen {a b c : steinerUnaryForestHistoryBitScanMachine.Cfg} {x y : ℕ}
    (first : HistoryBitScanRun a b x) (second : HistoryBitScanRun b c y) : HistoryBitScanRun a c (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ first second

private def historyBitScanSplit
    (part : StackPrefixMove (Fin 13) HistoryBitScanSymbol HistoryBitScanLabel HistoryBitScanRegister)
    (on : historyBitScanProgram part.again = part.code) (word remainder : List HistoryBitScanSymbol)
    (before after : Fin 13 → List HistoryBitScanSymbol)
    (input : before part.source = word++historyBitScanBoundary::remainder)
    (clean : historyBitScanBoundary ∉ word) (boundary : part.delimiter = some historyBitScanBoundary)
    (shape : part.afterTapes word (historyBitScanBoundary::remainder) before = after) (initial : part.initial = historyBitScanInitial) :
    HistoryBitScanRun (historyBitScanCfg (some part.again) before) (historyBitScanCfg part.after after) (word.length+1) := by
  have allowed (symbol : HistoryBitScanSymbol) (member : symbol ∈ word) : part.accept (some symbol) = true := by
    have distinct : symbol ≠ historyBitScanBoundary := fun same => clean (same ▸ member)
    simp only [StackPrefixMove.accept,boundary,ne_eq,Option.some.injEq,decide_eq_true_eq]
    exact distinct
  have stop : part.accept (historyBitScanBoundary::remainder).head? = false := by simp [StackPrefixMove.accept,boundary]
  have run := part.run (host := historyBitScanProgram) on word (historyBitScanBoundary::remainder) before input allowed stop
  rw [shape,initial] at run
  exact run

private def historyBitScanMoveAll
    (part : StackPrefixMove (Fin 13) HistoryBitScanSymbol HistoryBitScanLabel HistoryBitScanRegister)
    (on : historyBitScanProgram part.again = part.code) (word : List HistoryBitScanSymbol)
    (before after : Fin 13 → List HistoryBitScanSymbol) (input : before part.source = word)
    (boundary : part.delimiter = none) (shape : part.afterTapes word [] before = after) (initial : part.initial = historyBitScanInitial) :
    HistoryBitScanRun (historyBitScanCfg (some part.again) before) (historyBitScanCfg part.after after) (word.length+1) := by
  have run := part.runAll (host := historyBitScanProgram) on word before input boundary
  rw [shape,initial] at run
  exact run

private theorem historyBitScanWire_clean (word : List (Option Bool)) : historyBitScanBoundary ∉ word.map historyBitScanWire := by
  intro found
  obtain ⟨value,_,equal⟩ := List.mem_map.mp found
  contradiction

private theorem historyBitScanRows_cons (first : List Bool × List Bool) (rest : List (List Bool × List Bool)) :
    encodeSteinerUnaryForestHistoryBitScanRows (first::rest) =
      historyBitScanRow first++historyBitScanBoundary::encodeSteinerUnaryForestHistoryBitScanRows rest := by
  simp only [encodeSteinerUnaryForestHistoryBitScanRows,List.flatMap_cons,List.append_assoc,List.singleton_append]

private def historyBitScanStartRun (sampleTier tier : ℕ) (state : ℕ × Bool) (rows : List (List Bool × List Bool)) :
    let header := steinerUnaryForestHistoryBitScanHeader sampleTier tier
    let stream := encodeSteinerUnaryForestHistoryBitScanRows rows
    HistoryBitScanRun
      (historyBitScanCfg (some .start) (historyBitScanTapes (encodeSteinerUnaryForestHistoryBitScan sampleTier tier state rows) [] [] [] []))
      (historyBitScanCfg (some (.peek state.2)) (historyBitScanTapes stream (historyBitScanTallies state.1) header.reverse [] []))
      (header.length+state.1+3) := by
  let header := steinerUnaryForestHistoryBitScanHeader sampleTier tier
  let stream := encodeSteinerUnaryForestHistoryBitScanRows rows
  let parent := historyBitScanTallies state.1
  let suffix := parent++historyBitScanBoundary::stream
  let unmarked := header++historyBitScanBoundary::suffix
  let raw := historyBitScanWire (some state.2)::unmarked
  let before := historyBitScanTapes unmarked [] [] [] []
  let saved := historyBitScanTapes suffix [] header.reverse [] []
  let after := historyBitScanTapes stream parent header.reverse [] []
  let readHeader := historyBitScanTransfer state.2 .header
  let readParent := historyBitScanTransfer state.2 .parent
  have first : HistoryBitScanRun (historyBitScanCfg (some .start) (historyBitScanTapes raw [] [] [] []))
      (historyBitScanCfg (some (.move .header state.2)) before) 1 := by
    apply historyBitScanOne
    cases flag : state.2 <;> simp only [raw,flag]
    all_goals
      change some (TM2.stepAux (historyBitScanProgram .start) historyBitScanInitial _) = _
      apply congrArg some
      apply congrArg (TM2.Cfg.mk _ historyBitScanInitial)
      funext slot
      fin_cases slot <;> rfl
  have headerShape : readHeader.afterTapes header (historyBitScanBoundary::suffix) before = saved := by
    change Function.update (Function.update before (10 : Fin 13) ([]++header.reverse++before 10)) 0 suffix = _
    have empty : before 10 = [] := rfl
    rw [empty,List.nil_append,List.append_nil]
    funext slot
    fin_cases slot <;> rfl
  have parentShape : readParent.afterTapes parent (historyBitScanBoundary::stream) saved = after := by
    change Function.update (Function.update saved (6 : Fin 13) ([]++parent.reverse++saved 6)) 0 stream = _
    have empty : saved 6 = [] := rfl
    rw [empty,List.nil_append,List.append_nil]
    simp only [parent,List.reverse_replicate]
    funext slot
    fin_cases slot <;> rfl
  have cleanHeader : historyBitScanBoundary ∉ header := by
    unfold header steinerUnaryForestHistoryBitScanHeader
    rw [← List.map_map]
    exact historyBitScanWire_clean _
  have cleanParent : historyBitScanBoundary ∉ parent := by
    intro found
    have equal := List.eq_of_mem_replicate found
    contradiction
  have second := historyBitScanSplit readHeader rfl header suffix before saved rfl cleanHeader rfl headerShape rfl
  have third := historyBitScanSplit readParent rfl parent stream saved after rfl cleanParent rfl parentShape rfl
  have run := historyBitScanThen (historyBitScanThen first second) third
  refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
  change 1+(header.length+1)+(parent.length+1) ≤ header.length+state.1+3
  simp only [parent,List.length_replicate]
  omega

private def historyBitScanPeek (accepted : Bool) (first : HistoryBitScanSymbol)
    (rest parent header : List HistoryBitScanSymbol) :
    HistoryBitScanRun
      (historyBitScanCfg (some (.peek accepted)) (historyBitScanTapes (first::rest) parent header [] []))
      (historyBitScanCfg (some (.move .readRow accepted)) (historyBitScanTapes (first::rest) parent header [] [])) 1 := by
  let before := historyBitScanTapes (first::rest) parent header [] []
  apply historyBitScanOne
  change some (TM2.stepAux (historyBitScanProgram (.peek accepted)) historyBitScanInitial before) = _
  have front : before 0 = first::rest := rfl
  rw [historyBitScanProgram,historyBitScanPop,TM2.stepAux,front,List.head?_cons,List.tail_cons]
  change some (historyBitScanCfg (some (.move .readRow accepted))
     (Function.update (Function.update before 0 rest) 0 (first::(Function.update before 0 rest) 0))) = _
  rw [Function.update_self,Function.update_idem,← front,Function.update_eq_self]
  rfl

private def historyBitScanStepInput (sampleTier tier parent : ℕ) (words : List Bool × List Bool) : SteinerForestHistoryBitInput :=
  ⟨sampleTier,tier,parent,words.1,words.2⟩

private theorem historyBitScanStepFrame (sampleTier tier parent : ℕ) (words : List Bool × List Bool) :
    (encodeSteinerUnaryForestHistoryBitStep (historyBitScanStepInput sampleTier tier parent words)).map historyBitScanWire =
      steinerUnaryForestHistoryBitScanHeader sampleTier tier++
        (historyBitScanTallies parent++historyBitScanWire (some false)::historyBitScanWire none::historyBitScanRow words) := by
  have header : encodeSteinerUnaryFactorProduct [sampleTier,tier,parent] =
      encodeSteinerUnaryFactorProduct [sampleTier,tier]++(List.replicate parent true++[false]) := by
    change (([sampleTier,tier]++[parent]).flatMap (fun n => List.replicate n true++[false])) =
      ([sampleTier,tier].flatMap (fun n => List.replicate n true++[false]))++_
    simp only [List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil]
  change (((encodeSteinerUnaryFactorProduct [sampleTier,tier,parent]).map some)++none::(words.1.map some++none::words.2.map some)).map
    historyBitScanWire = _
  rw [header]
  simp only [steinerUnaryForestHistoryBitScanHeader,historyBitScanRow,List.map_append,List.map_cons,List.map_nil,
    List.map_map,List.map_replicate,List.append_assoc,List.cons_append,List.nil_append]

private theorem historyBitScanStepLength (sampleTier tier parent : ℕ) (words : List Bool × List Bool) :
    (encodeSteinerUnaryForestHistoryBitStep (historyBitScanStepInput sampleTier tier parent words)).length =
      (steinerUnaryForestHistoryBitScanHeader sampleTier tier).length+parent+(historyBitScanRow words).length+2 := by
  have shape := congrArg List.length (historyBitScanStepFrame sampleTier tier parent words)
  simp only [List.length_map,List.length_append,List.length_cons,List.length_replicate] at shape
  omega

private def historyBitScanPrepareRow (sampleTier tier : ℕ) (state : ℕ × Bool) (words : List Bool × List Bool)
    (rest : List HistoryBitScanSymbol) :
    let header := steinerUnaryForestHistoryBitScanHeader sampleTier tier
    let row := historyBitScanRow words
    let child := (encodeSteinerUnaryForestHistoryBitStep (historyBitScanStepInput sampleTier tier state.1 words)).map historyBitScanWire
    HistoryBitScanRun
      (historyBitScanCfg (some (.peek state.2)) (historyBitScanTapes (row++historyBitScanBoundary::rest)
        (historyBitScanTallies state.1) header.reverse [] []))
      (historyBitScanCfg (some (.step state.2 HistoryBitScanChild.main)) (historyBitScanTapes rest [] header.reverse child []))
      (2*row.length+state.1+2*header.length+6) := by
  let header := steinerUnaryForestHistoryBitScanHeader sampleTier tier
  let row := historyBitScanRow words
  let live := row++historyBitScanBoundary::rest
  let parent := historyBitScanTallies state.1
  let suffix := historyBitScanWire (some false)::historyBitScanWire none::row
  let child := (encodeSteinerUnaryForestHistoryBitStep (historyBitScanStepInput sampleTier tier state.1 words)).map historyBitScanWire
  let before := historyBitScanTapes live parent header.reverse [] []
  let saved := historyBitScanTapes rest parent header.reverse [] row.reverse
  let restored := historyBitScanTapes rest parent header.reverse suffix []
  let withParent := historyBitScanTapes rest [] header.reverse (parent++suffix) []
  let ready := historyBitScanTapes rest [] header.reverse child []
  let splitRow := historyBitScanTransfer state.2 .readRow
  let feedRow := historyBitScanTransfer state.2 .feedRow
  let feedParent := historyBitScanTransfer state.2 .feedParent
  let copy := historyBitScanCopy state.2
  have peek : HistoryBitScanRun (historyBitScanCfg (some (.peek state.2)) before)
      (historyBitScanCfg (some (.move .readRow state.2)) before) 1 := by
    have present : live ≠ [] := by simp [live]
    cases shape : live with
    | nil => contradiction
    | cons first remaining =>
      unfold before
      rw [shape]
      exact historyBitScanPeek state.2 first remaining parent header.reverse
  have savedShape : splitRow.afterTapes row (historyBitScanBoundary::rest) before = saved := by
    change Function.update (Function.update before (12 : Fin 13) ([]++row.reverse++before 12)) 0 rest = _
    have vacant : before 12 = [] := rfl
    rw [vacant,List.nil_append,List.append_nil]
    funext slot
    fin_cases slot <;> rfl
  have rowShape : feedRow.afterTapes row.reverse [] saved = restored := by
    change Function.update (Function.update saved (11 : Fin 13)
      ([historyBitScanWire (some false),historyBitScanWire none]++row.reverse.reverse++saved 11)) 12 [] = _
    have vacant : saved 11 = [] := rfl
    rw [vacant,List.reverse_reverse,List.append_nil]
    funext slot
    fin_cases slot <;> rfl
  have parentShape : feedParent.afterTapes parent [] restored = withParent := by
    change Function.update (Function.update restored (11 : Fin 13) ([]++parent.reverse++restored 11)) 6 [] = _
    have there : restored 11 = suffix := rfl
    rw [there,List.nil_append]
    simp only [parent,List.reverse_replicate]
    funext slot
    fin_cases slot <;> rfl
  have rawShape : header++(parent++suffix) = child := (historyBitScanStepFrame sampleTier tier state.1 words).symm
  have copiedShape : Function.update withParent (11 : Fin 13) (header.reverse.reverse++withParent 11) = ready := by
    have there : withParent 11 = parent++suffix := rfl
    rw [there,List.reverse_reverse,rawShape]
    funext slot
    fin_cases slot <;> rfl
  have first := historyBitScanSplit splitRow rfl row rest before saved rfl (historyBitScanWire_clean _) rfl savedShape rfl
  have second := historyBitScanMoveAll feedRow rfl row.reverse saved restored rfl rfl rowShape rfl
  have third := historyBitScanMoveAll feedParent rfl parent restored withParent rfl rfl parentShape rfl
  have fourth := copy.run (host := historyBitScanProgram) rfl rfl header.reverse withParent rfl rfl
  change HistoryBitScanRun (historyBitScanCfg (some (.copy state.2)) withParent)
    (historyBitScanCfg (some (.step state.2 HistoryBitScanChild.main))
      (Function.update withParent 11 (header.reverse.reverse++withParent 11))) (2*header.reverse.length+2) at fourth
  rw [copiedShape] at fourth
  have run := historyBitScanThen (historyBitScanThen (historyBitScanThen (historyBitScanThen peek first) second) third) fourth
  refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
  change 1+(row.length+1)+(row.reverse.length+1)+(parent.length+1)+(2*header.reverse.length+2) ≤
    2*row.length+state.1+2*header.length+6
  simp only [parent,List.length_replicate,List.length_reverse]
  omega

private noncomputable def historyBitScanChildRun (sampleTier tier : ℕ) (state : ℕ × Bool)
    (words : List Bool × List Bool) (rest : List HistoryBitScanSymbol) :
    let header := (steinerUnaryForestHistoryBitScanHeader sampleTier tier).reverse
    let input := historyBitScanStepInput sampleTier tier state.1 words
    let raw := encodeSteinerUnaryForestHistoryBitStep input
    let answer := steinerUnaryForestHistoryBitStepAnswer input
    HistoryBitScanRun
      (historyBitScanCfg (some (.step state.2 HistoryBitScanChild.main)) (historyBitScanTapes rest [] header (raw.map historyBitScanWire) []))
      (historyBitScanCfg (some (.take state.2)) (historyBitScanTapes rest (answer.map historyBitScanWire) header [] []))
      (9*raw.length+10) := by
  let header := (steinerUnaryForestHistoryBitScanHeader sampleTier tier).reverse
  let input := historyBitScanStepInput sampleTier tier state.1 words
  let raw := encodeSteinerUnaryForestHistoryBitStep input
  let answer := steinerUnaryForestHistoryBitStepAnswer input
  let passive := historyBitScanTapes rest [] header [] []
  let tag := historyBitScanChildTag state.2
  have vacant (slot : Fin 10) : passive (historyBitScanChildSlots slot) = [] := by
    fin_cases slot <;> rfl
  have first := StackIndexEmbedding.mountedReturn_mappedSingleton historyBitScanChildSlots tag
    (.take state.2) passive vacant (initList HistoryBitScanChild raw) 0 raw (.step state.2 HistoryBitScanChild.main)
    historyBitScanInitial rfl rfl (fun _ => rfl)
  have last := StackIndexEmbedding.mountedReturn_mappedSingleton historyBitScanChildSlots tag
    (.take state.2) passive vacant (haltList HistoryBitScanChild answer) 6 answer (.take state.2)
    historyBitScanInitial rfl rfl (fun _ => rfl)
  have run := StackIndexEmbedding.mountedReturn_run historyBitScanChildSlots tag (.take state.2) passive
    (base := HistoryBitScanChild.m) (host := historyBitScanProgram) (fun _ => rfl)
    (steinerUnaryForestHistoryBitStepMachine_run input)
  rw [first,last] at run
  have feed : Function.update passive (historyBitScanChildSlots (0 : Fin 10)) (raw.map tag.writeSymbol) =
      historyBitScanTapes rest [] header (raw.map historyBitScanWire) [] := by
    funext slot
    fin_cases slot <;> rfl
  have read : Function.update passive (historyBitScanChildSlots (6 : Fin 10)) (answer.map tag.writeSymbol) =
      historyBitScanTapes rest (answer.map historyBitScanWire) header [] [] := by
    funext slot
    fin_cases slot <;> rfl
  rw [feed,read] at run
  exact run

private def historyBitScanTake (accepted verdict : Bool) (nextCode : ℕ) (rest header : List HistoryBitScanSymbol) :
    HistoryBitScanRun (historyBitScanCfg (some (.take accepted))
      (historyBitScanTapes rest (historyBitScanWire (some verdict)::historyBitScanTallies nextCode) header [] []))
      (historyBitScanCfg (some (.peek (accepted && verdict)))
        (historyBitScanTapes rest (historyBitScanTallies nextCode) header [] [])) 1 := by
  cases accepted <;> cases verdict
  all_goals
    apply historyBitScanOne
    change some (TM2.stepAux (historyBitScanProgram (.take _)) historyBitScanInitial _) = _
    apply congrArg some
    apply congrArg (TM2.Cfg.mk _ historyBitScanInitial)
    funext slot
    fin_cases slot <;> rfl

private noncomputable def historyBitScanRowRun (sampleTier tier : ℕ) (state : ℕ × Bool)
    (words : List Bool × List Bool) (rest : List HistoryBitScanSymbol) :
    let header := steinerUnaryForestHistoryBitScanHeader sampleTier tier
    let row := historyBitScanRow words
    let next := steinerForestHistoryBitScan sampleTier tier state [words]
    HistoryBitScanRun
      (historyBitScanCfg (some (.peek state.2)) (historyBitScanTapes (row++historyBitScanBoundary::rest)
        (historyBitScanTallies state.1) header.reverse [] []))
      (historyBitScanCfg (some (.peek next.2))
        (historyBitScanTapes rest (historyBitScanTallies next.1) header.reverse [] []))
      (11*(header.length+state.1+row.length)+35) := by
  let header := steinerUnaryForestHistoryBitScanHeader sampleTier tier
  let row := historyBitScanRow words
  let input := historyBitScanStepInput sampleTier tier state.1 words
  let raw := encodeSteinerUnaryForestHistoryBitStep input
  let width := steinerForestHistoryWidthStep sampleTier tier state.1 (binaryWordValue words.1).size (binaryWordValue words.2).size
  let answer := steinerUnaryForestHistoryBitStepAnswer input
  have packed := historyBitScanPrepareRow sampleTier tier state words rest
  have step := historyBitScanChildRun sampleTier tier state words rest
  have shape : answer.map historyBitScanWire = historyBitScanWire (some width.2)::historyBitScanTallies width.1 := by
    change (((width.2::List.replicate width.1 true).map some).map historyBitScanWire) = _
    simp only [List.map_cons,List.map_replicate]
  change HistoryBitScanRun
    (historyBitScanCfg (some (.step state.2 HistoryBitScanChild.main)) (historyBitScanTapes rest [] header.reverse (raw.map historyBitScanWire) []))
    (historyBitScanCfg (some (.take state.2)) (historyBitScanTapes rest (answer.map historyBitScanWire) header.reverse [] []))
    (9*raw.length+10) at step
  rw [shape] at step
  have run := historyBitScanThen (historyBitScanThen packed step) (historyBitScanTake state.2 width.2 width.1 rest header.reverse)
  refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
  change 2*row.length+state.1+2*header.length+6+(9*raw.length+10)+1 ≤ 11*(header.length+state.1+row.length)+35
  have length : raw.length = header.length+state.1+row.length+2 := historyBitScanStepLength sampleTier tier state.1 words
  rw [length]
  omega

private def historyBitScanEraseRun (accepted : Bool) (parent : ℕ) (header : List HistoryBitScanSymbol) :
    HistoryBitScanRun (historyBitScanCfg (some (.erase accepted)) (historyBitScanTapes [] (historyBitScanTallies parent) header [] []))
      (haltList steinerUnaryForestHistoryBitScanMachine (historyBitScanWire (some accepted)::historyBitScanTallies parent))
      (header.length+1) := by
  induction header with
  | nil =>
    apply historyBitScanOne
    change some (TM2.stepAux (historyBitScanProgram (.erase accepted)) historyBitScanInitial _) = _
    apply congrArg some
    apply congrArg (TM2.Cfg.mk none historyBitScanInitial)
    funext slot
    fin_cases slot <;> rfl
  | cons first rest ih =>
    have head : HistoryBitScanRun
        (historyBitScanCfg (some (.erase accepted)) (historyBitScanTapes [] (historyBitScanTallies parent) (first::rest) [] []))
        (historyBitScanCfg (some (.erase accepted)) (historyBitScanTapes [] (historyBitScanTallies parent) rest [] [])) 1 := by
      apply historyBitScanOne
      change some (TM2.stepAux (historyBitScanProgram (.erase accepted)) historyBitScanInitial _) = _
      apply congrArg some
      apply congrArg (TM2.Cfg.mk (some (HistoryBitScanLabel.erase accepted)) historyBitScanInitial)
      funext slot
      fin_cases slot <;> rfl
    have run := historyBitScanThen head ih
    simpa only [List.length_cons,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using run

private def historyBitScanEndRun (sampleTier tier : ℕ) (state : ℕ × Bool) :
    let header := steinerUnaryForestHistoryBitScanHeader sampleTier tier
    HistoryBitScanRun (historyBitScanCfg (some (.peek state.2))
      (historyBitScanTapes [] (historyBitScanTallies state.1) header.reverse [] []))
      (haltList steinerUnaryForestHistoryBitScanMachine (steinerUnaryForestHistoryBitScanAnswer sampleTier tier state []))
      (header.length+2) := by
  let header := steinerUnaryForestHistoryBitScanHeader sampleTier tier
  let before := historyBitScanTapes [] (historyBitScanTallies state.1) header.reverse [] []
  have peek : HistoryBitScanRun (historyBitScanCfg (some (.peek state.2)) before)
      (historyBitScanCfg (some (.erase state.2)) before) 1 := by
    apply historyBitScanOne
    change some (TM2.stepAux (historyBitScanProgram (.peek state.2)) historyBitScanInitial before) = _
    apply congrArg some
    apply congrArg (TM2.Cfg.mk (some (HistoryBitScanLabel.erase state.2)) historyBitScanInitial)
    funext slot
    fin_cases slot <;> rfl
  have run := historyBitScanThen peek (historyBitScanEraseRun state.2 state.1 header.reverse)
  refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
  change 1+(header.reverse.length+1) ≤ header.length+2
  rw [List.length_reverse]
  omega

private noncomputable def historyBitScanRowsRun (sampleTier tier limit : ℕ)
    (state : ℕ × Bool) (rows : List (List Bool × List Bool))
    (fits : (steinerUnaryForestHistoryBitScanHeader sampleTier tier).length+state.1+
        (encodeSteinerUnaryForestHistoryBitScanRows rows).length ≤ limit) :
    let header := steinerUnaryForestHistoryBitScanHeader sampleTier tier
    let stream := encodeSteinerUnaryForestHistoryBitScanRows rows
    HistoryBitScanRun (historyBitScanCfg (some (.peek state.2))
      (historyBitScanTapes stream (historyBitScanTallies state.1) header.reverse [] []))
      (haltList steinerUnaryForestHistoryBitScanMachine (steinerUnaryForestHistoryBitScanAnswer sampleTier tier state rows))
      (rows.length*(11*limit+35)+header.length+2) := by
  let header := steinerUnaryForestHistoryBitScanHeader sampleTier tier
  induction rows generalizing state with
  | nil =>
    change HistoryBitScanRun (historyBitScanCfg (some (.peek state.2))
      (historyBitScanTapes [] (historyBitScanTallies state.1) header.reverse [] []))
      (haltList steinerUnaryForestHistoryBitScanMachine
        (steinerUnaryForestHistoryBitScanAnswer sampleTier tier state [])) (0*(11*limit+35)+header.length+2)
    rw [Nat.zero_mul,Nat.zero_add]
    exact historyBitScanEndRun sampleTier tier state
  | cons words rows ih =>
    let next := steinerForestHistoryBitScan sampleTier tier state [words]
    let rest := encodeSteinerUnaryForestHistoryBitScanRows rows
    let row := historyBitScanRow words
    have count : (encodeSteinerUnaryForestHistoryBitScanRows (words::rows)).length = row.length+1+rest.length := by
      rw [historyBitScanRows_cons,List.length_append,List.length_cons]
      change row.length+(rest.length+1) = row.length+1+rest.length
      omega
    change header.length+state.1+(encodeSteinerUnaryForestHistoryBitScanRows (words::rows)).length ≤ limit at fits
    rw [count] at fits
    have bound : next.1 ≤ state.1 := steinerForestHistoryBitScan_code_le sampleTier tier state [words]
    have remaining : header.length+next.1+rest.length ≤ limit := by omega
    have first := historyBitScanRowRun sampleTier tier state words rest
    have later := ih next remaining
    have run := historyBitScanThen first later
    have same : steinerUnaryForestHistoryBitScanAnswer sampleTier tier state (words::rows) =
        steinerUnaryForestHistoryBitScanAnswer sampleTier tier next rows := rfl
    change HistoryBitScanRun (historyBitScanCfg (some (.peek state.2))
      (historyBitScanTapes (encodeSteinerUnaryForestHistoryBitScanRows (words::rows)) (historyBitScanTallies state.1) header.reverse [] []))
      (haltList steinerUnaryForestHistoryBitScanMachine (steinerUnaryForestHistoryBitScanAnswer sampleTier tier state (words::rows))) _
    rw [historyBitScanRows_cons,same]
    refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
    change 11*(header.length+state.1+row.length)+35+(rows.length*(11*limit+35)+header.length+2) ≤
      (rows.length+1)*(11*limit+35)+header.length+2
    rw [Nat.add_mul,Nat.one_mul]
    omega

private theorem historyBitScanInputLength (sampleTier tier : ℕ) (state : ℕ × Bool) (rows : List (List Bool × List Bool)) :
    (encodeSteinerUnaryForestHistoryBitScan sampleTier tier state rows).length =
      (steinerUnaryForestHistoryBitScanHeader sampleTier tier).length+state.1+
        (encodeSteinerUnaryForestHistoryBitScanRows rows).length+3 := by
  simp only [encodeSteinerUnaryForestHistoryBitScan,List.length_cons,List.length_append,List.length_replicate]
  omega

private theorem historyBitScanRowCount_le (rows : List (List Bool × List Bool)) :
    rows.length ≤ (encodeSteinerUnaryForestHistoryBitScanRows rows).length := by
  induction rows with
  | nil => exact Nat.zero_le _
  | cons head tail ih =>
    rw [historyBitScanRows_cons,List.length_cons,List.length_append,List.length_cons]
    omega

/-- The decreasing width keeps the final result bounded by the initial frame. -/
theorem steinerUnaryForestHistoryBitScanAnswer_length_le (sampleTier tier : ℕ) (state : ℕ × Bool)
    (rows : List (List Bool × List Bool)) :
    (steinerUnaryForestHistoryBitScanAnswer sampleTier tier state rows).length ≤
      (encodeSteinerUnaryForestHistoryBitScan sampleTier tier state rows).length := by
  rw [historyBitScanInputLength]
  simp only [steinerUnaryForestHistoryBitScanAnswer,List.length_cons,List.length_replicate]
  have code := steinerForestHistoryBitScan_code_le sampleTier tier state rows
  omega

/-- The native loop realizes the complete history scan in quadratic time in the framed input length. -/
noncomputable def steinerUnaryForestHistoryBitScanMachine_run (sampleTier tier : ℕ) (state : ℕ × Bool)
    (rows : List (List Bool × List Bool)) :
    let raw := encodeSteinerUnaryForestHistoryBitScan sampleTier tier state rows
    TM2OutputsInTime steinerUnaryForestHistoryBitScanMachine raw
      (some (steinerUnaryForestHistoryBitScanAnswer sampleTier tier state rows)) (11*raw.length^2+37*raw.length+2) := by
  let raw := encodeSteinerUnaryForestHistoryBitScan sampleTier tier state rows
  let header := steinerUnaryForestHistoryBitScanHeader sampleTier tier
  let output := steinerUnaryForestHistoryBitScanAnswer sampleTier tier state rows
  have shape : raw.length = header.length+state.1+(encodeSteinerUnaryForestHistoryBitScanRows rows).length+3 :=
    historyBitScanInputLength sampleTier tier state rows
  have fits : header.length+state.1+(encodeSteinerUnaryForestHistoryBitScanRows rows).length ≤ raw.length := by omega
  have setup := historyBitScanStartRun sampleTier tier state rows
  have loop := historyBitScanRowsRun sampleTier tier raw.length state rows fits
  have run := historyBitScanThen setup loop
  have initial : initList steinerUnaryForestHistoryBitScanMachine raw =
      historyBitScanCfg (some .start) (historyBitScanTapes raw [] [] [] []) := by
    apply congrArg (TM2.Cfg.mk (some HistoryBitScanLabel.start) historyBitScanInitial)
    funext slot
    fin_cases slot <;> rfl
  change EvalsToInTime _ (initList steinerUnaryForestHistoryBitScanMachine raw) (some (haltList _ output)) _
  rw [initial]
  refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
  let X := raw.length
  have rowsFit : rows.length ≤ X := (historyBitScanRowCount_le rows).trans (by omega)
  have multiplied := Nat.mul_le_mul_right (11*X+35) rowsFit
  change header.length+state.1+3+(rows.length*(11*X+35)+header.length+2) ≤ 11*X^2+37*X+2
  calc
    _ ≤ X+(X*(11*X+35)+X+2) := by omega
    _ = _ := by ring

noncomputable def steinerUnaryForestHistoryBitScanMachine_polytime :
    TM2ComputableInPolyTime
      (fun input : ℕ × ℕ × (ℕ × Bool) × List (List Bool × List Bool) =>
        encodeSteinerUnaryForestHistoryBitScan input.1 input.2.1 input.2.2.1 input.2.2.2)
      id (fun input => steinerUnaryForestHistoryBitScanAnswer input.1 input.2.1 input.2.2.1 input.2.2.2) where
  tm := steinerUnaryForestHistoryBitScanMachine
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time := Polynomial.C 11*Polynomial.X^2+Polynomial.C 37*Polynomial.X+Polynomial.C 2
  outputsFun input := by
    simpa only [Equiv.refl,id_eq,List.map_id_fun,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,
      Polynomial.eval_X,Polynomial.eval_C] using
      steinerUnaryForestHistoryBitScanMachine_run input.1 input.2.1 input.2.2.1 input.2.2.2

end OnlineReachabilityPreservers
