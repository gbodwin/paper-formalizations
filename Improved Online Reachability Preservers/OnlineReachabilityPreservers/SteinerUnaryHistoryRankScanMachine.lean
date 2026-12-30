import Mathlib.Data.Fin.VecNotation
import OnlineReachabilityPreservers.SteinerStackWordCopy
import OnlineReachabilityPreservers.SteinerUnaryHistoryRankAdvanceMachine

/-! Advance the exact prefix rank at every original history label. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private def historyRankScanValues (vertices : ℕ) : ℕ → ℕ → List ℕ → List ℕ
  | _, _, [] => []
  | remaining, parent, label::suffix =>
    let next := steinerHistoryRankAdvance ⟨remaining-1,vertices,parent,label⟩
    next::historyRankScanValues vertices (remaining-1) next suffix

/-- Scan the nonroot prefix ranks, starting with the root rank zero. -/
def steinerHistoryPrefixRanks (vertices height : ℕ) (labels : List ℕ) : List ℕ :=
  historyRankScanValues vertices height 0 labels

private abbrev HistoryRankScanSymbol := Unit ⊕ Option Bool
private def historyRankScanBoundary : HistoryRankScanSymbol := Sum.inl ()
private def historyRankScanWire (symbol : Option Bool) : HistoryRankScanSymbol := Sum.inr symbol
private abbrev historyRankScanTallies (count : ℕ) : List HistoryRankScanSymbol :=
  List.replicate count (historyRankScanWire (some true))

/-- Each label or returned rank occupies one unary record. -/
def encodeSteinerUnaryHistoryRankWords (values : List ℕ) : List (Unit ⊕ Option Bool) :=
  values.flatMap fun value => historyRankScanTallies value++[historyRankScanBoundary]

/-- The reused vertex count and initial remaining depth precede the labels. -/
def encodeSteinerUnaryHistoryRankScan (vertices height : ℕ) (labels : List ℕ) : List (Unit ⊕ Option Bool) :=
  historyRankScanTallies vertices++historyRankScanBoundary::
    (historyRankScanTallies height++historyRankScanBoundary::encodeSteinerUnaryHistoryRankWords labels)

/-- Return all nonroot prefix ranks in increasing depth order. -/
def steinerUnaryHistoryRankScanAnswer (vertices height : ℕ) (labels : List ℕ) : List (Unit ⊕ Option Bool) :=
  encodeSteinerUnaryHistoryRankWords (steinerHistoryPrefixRanks vertices height labels)

private theorem historyRankScanWords_cons (first : ℕ) (rest : List ℕ) :
    encodeSteinerUnaryHistoryRankWords (first::rest) =
      historyRankScanTallies first++historyRankScanBoundary::encodeSteinerUnaryHistoryRankWords rest := by
  simp only [encodeSteinerUnaryHistoryRankWords,List.flatMap_cons,List.append_assoc,List.cons_append,List.nil_append]

private theorem historyRankScanWords_length_cons (first : ℕ) (rest : List ℕ) :
    (encodeSteinerUnaryHistoryRankWords (first::rest)).length =
      first+1+(encodeSteinerUnaryHistoryRankWords rest).length := by
  rw [historyRankScanWords_cons]
  simp only [List.length_append,List.length_replicate,List.length_cons]
  omega

private abbrev HistoryRankScanChild := steinerUnaryHistoryRankAdvanceMachine
private instance : Fintype HistoryRankScanChild.Λ := HistoryRankScanChild.ΛFin
private instance : Fintype HistoryRankScanChild.σ := HistoryRankScanChild.σFin

private inductive HistoryRankScanMove where
  | saveSize | saveDepth | readLabel | feedParent | reverse
  deriving DecidableEq

private instance : Fintype HistoryRankScanMove where
  elems := {.saveSize,.saveDepth,.readLabel,.feedParent,.reverse}
  complete := by intro part; cases part <;> simp

private inductive HistoryRankScanCopy where
  | size | depth | rank
  deriving DecidableEq

private instance : Fintype HistoryRankScanCopy where
  elems := {.size,.depth,.rank}
  complete := by intro part; cases part <;> simp

private inductive HistoryRankScanLabel where
  | move (part : HistoryRankScanMove) | peek | decrement | countDelimiter | mark
  | copy (field : HistoryRankScanCopy) | restore (field : HistoryRankScanCopy) | erase (field : HistoryRankScanCopy)
  | advance (label : HistoryRankScanChild.Λ)
  deriving Fintype

private abbrev HistoryRankScanRegister := Option HistoryRankScanSymbol × HistoryRankScanChild.σ
private abbrev HistoryRankScanCode := StackMachineTag.Program (Fin 17) HistoryRankScanSymbol HistoryRankScanLabel HistoryRankScanRegister

private def historyRankScanRegister (read : Option HistoryRankScanSymbol) : HistoryRankScanRegister :=
  (read,HistoryRankScanChild.initialState)

private def historyRankScanInitial := historyRankScanRegister none

private def historyRankScanNext (label : HistoryRankScanLabel) : HistoryRankScanCode :=
  load (fun _ => historyRankScanInitial) (goto fun _ => label)

private def historyRankScanPop (port : Fin 17) (after : HistoryRankScanCode) : HistoryRankScanCode :=
  pop port (fun _ => historyRankScanRegister) after

private def historyRankScanSlots : Fin 11 ↪ Fin 17 :=
  (Fin.castLEEmb (by decide)).trans (Equiv.swap (0 : Fin 17) 11).toEmbedding

private def historyRankScanTag : StackMachineTag (Option Bool) HistoryRankScanSymbol HistoryRankScanChild.Λ
    HistoryRankScanLabel HistoryRankScanChild.σ HistoryRankScanRegister where
  writeSymbol := historyRankScanWire
  readSymbol := Sum.getRight?
  writeLabel := .advance
  writeRegister r := (none,r)
  readRegister := Prod.snd
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def historyRankScanMove (source destination : Fin 17) (apart : source ≠ destination)
    (delimiter : Option HistoryRankScanSymbol) (inserted : List HistoryRankScanSymbol)
    (part : HistoryRankScanMove) (after : Option HistoryRankScanLabel) :
    StackPrefixMove (Fin 17) HistoryRankScanSymbol HistoryRankScanLabel HistoryRankScanRegister where
  source := source
  destination := destination
  apart := apart
  delimiter := delimiter
  insert := inserted
  again := .move part
  after := after
  initial := historyRankScanInitial
  record := historyRankScanRegister
  read := Prod.fst
  read_record _ := rfl

private def historyRankScanTransfer : HistoryRankScanMove →
    StackPrefixMove (Fin 17) HistoryRankScanSymbol HistoryRankScanLabel HistoryRankScanRegister
  | .saveSize => historyRankScanMove 0 12 (by decide) (some historyRankScanBoundary) [] .saveSize (some (.move .saveDepth))
  | .saveDepth => historyRankScanMove 0 13 (by decide) (some historyRankScanBoundary) [] .saveDepth (some .peek)
  | .readLabel => historyRankScanMove 0 11 (by decide) (some historyRankScanBoundary) [historyRankScanWire none]
    .readLabel (some (.move .feedParent))
  | .feedParent => historyRankScanMove 10 11 (by decide) none [historyRankScanWire none] .feedParent (some (.copy .size))
  | .reverse => historyRankScanMove 15 16 (by decide) none [] .reverse none

private def historyRankScanFieldPort : HistoryRankScanCopy → Fin 17
  | .size => 12
  | .depth => 13
  | .rank => 10

private def historyRankScanCopyPart (field : HistoryRankScanCopy) :
    StackWordCopy (Fin 17) HistoryRankScanSymbol HistoryRankScanLabel HistoryRankScanRegister where
  source := historyRankScanFieldPort field
  scratch := 14
  destination := match field with
    | .size | .depth => 11
    | .rank => 15
  source_scratch := by cases field <;> decide
  source_destination := by cases field <;> decide
  scratch_destination := by cases field <;> decide
  scan := .copy field
  restore := .restore field
  after := some (match field with
    | .size => .countDelimiter
    | .depth => .advance HistoryRankScanChild.main
    | .rank => .mark)
  initial := historyRankScanInitial
  record := historyRankScanRegister
  read := Prod.fst
  read_record _ := rfl

private def historyRankScanEraseNext : HistoryRankScanCopy → HistoryRankScanLabel
  | .size => .erase .depth
  | .depth => .erase .rank
  | .rank => .move .reverse

private def historyRankScanProgram : HistoryRankScanLabel → HistoryRankScanCode
  | .move part => (historyRankScanTransfer part).code
  | .peek => peek 0 (fun _ => historyRankScanRegister) (branch (fun r => r.1.isSome)
      (historyRankScanNext .decrement) (historyRankScanNext (.erase .size)))
  | .decrement => historyRankScanPop 13 (historyRankScanNext (.move .readLabel))
  | .copy field => (historyRankScanCopyPart field).scanCode
  | .restore field => (historyRankScanCopyPart field).restorePart.code
  | .countDelimiter => push 11 (fun _ => historyRankScanWire (some false)) (historyRankScanNext (.copy .depth))
  | .advance label => StackIndexEmbedding.statement historyRankScanSlots
      (historyRankScanTag.returningStatement (.copy .rank) (HistoryRankScanChild.m label))
  | .mark => push 15 (fun _ => historyRankScanBoundary) (historyRankScanNext .peek)
  | .erase field => historyRankScanPop (historyRankScanFieldPort field) (branch (fun r => r.1.isSome)
      (historyRankScanNext (.erase field)) (historyRankScanNext (historyRankScanEraseNext field)))

/-- Keep the vertex count and the decreasing depth live across one exact native update per label. -/
abbrev steinerUnaryHistoryRankScanMachine : FinTM2 where
  K := Fin 17
  k₀ := 0
  k₁ := 16
  Γ _ := HistoryRankScanSymbol
  Λ := HistoryRankScanLabel
  σ := HistoryRankScanRegister
  main := .move .saveSize
  initialState := historyRankScanInitial
  m := historyRankScanProgram

private def historyRankScanTapes (live rank child size depth scratch reversed output : List HistoryRankScanSymbol) :
    Fin 17 → List HistoryRankScanSymbol :=
  ![live,[],[],[],[],[],[],[],[],[],rank,child,size,depth,scratch,reversed,output]

private def historyRankScanCfg (label : Option HistoryRankScanLabel) (tapes : Fin 17 → List HistoryRankScanSymbol) :
    steinerUnaryHistoryRankScanMachine.Cfg := ⟨label,historyRankScanInitial,tapes⟩

private abbrev HistoryRankScanRun (a b : steinerUnaryHistoryRankScanMachine.Cfg) (clock : ℕ) :=
  EvalsToInTime steinerUnaryHistoryRankScanMachine.step a (some b) clock

private def historyRankScanOne {a b : steinerUnaryHistoryRankScanMachine.Cfg}
    (transition : steinerUnaryHistoryRankScanMachine.step a = some b) : HistoryRankScanRun a b 1 :=
  ⟨⟨1,transition⟩,le_rfl⟩

private def historyRankScanThen {a b c : steinerUnaryHistoryRankScanMachine.Cfg} {x y : ℕ}
    (first : HistoryRankScanRun a b x) (second : HistoryRankScanRun b c y) : HistoryRankScanRun a c (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ first second

private def historyRankScanSplit
    (part : StackPrefixMove (Fin 17) HistoryRankScanSymbol HistoryRankScanLabel HistoryRankScanRegister)
    (on : historyRankScanProgram part.again = part.code) (count : ℕ) (suffix : List HistoryRankScanSymbol)
    (before after : Fin 17 → List HistoryRankScanSymbol)
    (input : before part.source = historyRankScanTallies count++historyRankScanBoundary::suffix)
    (boundary : part.delimiter = some historyRankScanBoundary)
    (shape : part.afterTapes (historyRankScanTallies count) (historyRankScanBoundary::suffix) before = after)
    (initial : part.initial = historyRankScanInitial) :
    HistoryRankScanRun (historyRankScanCfg (some part.again) before) (historyRankScanCfg part.after after) (count+1) := by
  have allowed (letter : HistoryRankScanSymbol) (member : letter ∈ historyRankScanTallies count) : part.accept (some letter) = true := by
    have exact : letter = historyRankScanWire (some true) := (List.mem_replicate.mp member).2
    simp [exact,StackPrefixMove.accept,boundary,historyRankScanWire,historyRankScanBoundary]
  have stop : part.accept (historyRankScanBoundary::suffix).head? = false := by
    simp [StackPrefixMove.accept,boundary]
  have run := part.run (host := historyRankScanProgram) on (historyRankScanTallies count) (historyRankScanBoundary::suffix)
    before input allowed stop
  rw [shape,initial] at run
  change HistoryRankScanRun (historyRankScanCfg (some part.again) before) (historyRankScanCfg part.after after)
    ((historyRankScanTallies count).length+1) at run
  rw [List.length_replicate] at run
  exact run

private def historyRankScanMoveAll
    (part : StackPrefixMove (Fin 17) HistoryRankScanSymbol HistoryRankScanLabel HistoryRankScanRegister)
    (on : historyRankScanProgram part.again = part.code) (word : List HistoryRankScanSymbol)
    (before after : Fin 17 → List HistoryRankScanSymbol) (input : before part.source = word)
    (boundary : part.delimiter = none) (shape : part.afterTapes word [] before = after)
    (initial : part.initial = historyRankScanInitial) :
    HistoryRankScanRun (historyRankScanCfg (some part.again) before) (historyRankScanCfg part.after after) (word.length+1) := by
  have run := part.runAll (host := historyRankScanProgram) on word before input boundary
  rw [shape,initial] at run
  exact run

private def historyRankScanCopyRun (field : HistoryRankScanCopy) (count : ℕ)
    (before after : Fin 17 → List HistoryRankScanSymbol)
    (source : before (historyRankScanCopyPart field).source = historyRankScanTallies count)
    (scratch : before 14 = [])
    (shape : Function.update before (historyRankScanCopyPart field).destination
      ((historyRankScanTallies count).reverse++before (historyRankScanCopyPart field).destination) = after) :
    HistoryRankScanRun (historyRankScanCfg (some (.copy field)) before)
      (historyRankScanCfg (historyRankScanCopyPart field).after after) (2*count+2) := by
  let part := historyRankScanCopyPart field
  have run := part.run (host := historyRankScanProgram) rfl rfl (historyRankScanTallies count) before source scratch
  change HistoryRankScanRun (historyRankScanCfg (some (.copy field)) before)
    (historyRankScanCfg part.after (Function.update before part.destination
      ((historyRankScanTallies count).reverse++before part.destination))) (2*(historyRankScanTallies count).length+2) at run
  rw [shape,List.length_replicate] at run
  exact run

private def historyRankScanSaveRun (vertices height : ℕ) (labels : List ℕ) :
    let stream := encodeSteinerUnaryHistoryRankWords labels
    HistoryRankScanRun
      (historyRankScanCfg (some (.move .saveSize))
        (historyRankScanTapes (encodeSteinerUnaryHistoryRankScan vertices height labels) [] [] [] [] [] [] []))
      (historyRankScanCfg (some .peek)
        (historyRankScanTapes stream [] [] (historyRankScanTallies vertices) (historyRankScanTallies height) [] [] []))
      (vertices+height+2) := by
  let stream := encodeSteinerUnaryHistoryRankWords labels
  let depth := historyRankScanTallies height++historyRankScanBoundary::stream
  let before := historyRankScanTapes (encodeSteinerUnaryHistoryRankScan vertices height labels) [] [] [] [] [] [] []
  let middle := historyRankScanTapes depth [] [] (historyRankScanTallies vertices) [] [] [] []
  let after := historyRankScanTapes stream [] [] (historyRankScanTallies vertices) (historyRankScanTallies height) [] [] []
  let saveSize := historyRankScanTransfer .saveSize
  let saveDepth := historyRankScanTransfer .saveDepth
  have sizeShape : saveSize.afterTapes (historyRankScanTallies vertices) (historyRankScanBoundary::depth) before = middle := by
    change Function.update (Function.update before (12 : Fin 17) ([]++(historyRankScanTallies vertices).reverse++before 12)) 0 depth = _
    have vacant : before 12 = [] := rfl
    rw [vacant,List.nil_append,List.append_nil,List.reverse_replicate]
    funext port
    fin_cases port <;> rfl
  have depthShape : saveDepth.afterTapes (historyRankScanTallies height) (historyRankScanBoundary::stream) middle = after := by
    change Function.update (Function.update middle (13 : Fin 17) ([]++(historyRankScanTallies height).reverse++middle 13)) 0 stream = _
    have vacant : middle 13 = [] := rfl
    rw [vacant,List.nil_append,List.append_nil,List.reverse_replicate]
    funext port
    fin_cases port <;> rfl
  have first := historyRankScanSplit saveSize rfl vertices depth before middle rfl rfl sizeShape rfl
  have second := historyRankScanSplit saveDepth rfl height stream middle after rfl rfl depthShape rfl
  have run := historyRankScanThen first second
  refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
  omega

private def historyRankScanPeekPresent (first : HistoryRankScanSymbol)
    (rest parent size depth reversed : List HistoryRankScanSymbol) :
    HistoryRankScanRun
      (historyRankScanCfg (some .peek) (historyRankScanTapes (first::rest) parent [] size depth [] reversed []))
      (historyRankScanCfg (some .decrement) (historyRankScanTapes (first::rest) parent [] size depth [] reversed [])) 1 := by
  apply historyRankScanOne
  rfl

private def historyRankScanDecrement (remaining : ℕ) (live parent size reversed : List HistoryRankScanSymbol) :
    HistoryRankScanRun
      (historyRankScanCfg (some .decrement)
        (historyRankScanTapes live parent [] size (historyRankScanTallies remaining) [] reversed []))
      (historyRankScanCfg (some (.move .readLabel))
        (historyRankScanTapes live parent [] size (historyRankScanTallies (remaining-1)) [] reversed [])) 1 := by
  apply historyRankScanOne
  change some (TM2.stepAux (historyRankScanProgram .decrement) historyRankScanInitial _) = _
  apply congrArg some
  apply congrArg (TM2.Cfg.mk (some (HistoryRankScanLabel.move .readLabel)) historyRankScanInitial)
  funext port
  fin_cases port <;> cases remaining <;> rfl

private theorem historyRankScanChildFrame (vertices remaining parent label : ℕ) :
    (encodeSteinerUnaryHistoryRankAdvance ⟨remaining,vertices,parent,label⟩).map historyRankScanWire =
      historyRankScanTallies remaining++historyRankScanWire (some false)::
        (historyRankScanTallies vertices++historyRankScanWire none::
          (historyRankScanTallies parent++historyRankScanWire none::historyRankScanTallies label)) := by
  change (((List.replicate remaining true++false::List.replicate vertices true).map some)++none::
    (List.replicate parent (some true)++none::List.replicate label (some true))).map historyRankScanWire = _
  simp only [List.map_append,List.map_cons,List.map_replicate,List.append_assoc,List.cons_append]

private def historyRankScanPrepareRun (vertices remaining parent label : ℕ)
    (rest reversed : List HistoryRankScanSymbol) :
    let raw := encodeSteinerUnaryHistoryRankAdvance ⟨remaining-1,vertices,parent,label⟩
    HistoryRankScanRun
      (historyRankScanCfg (some .peek)
        (historyRankScanTapes (historyRankScanTallies label++historyRankScanBoundary::rest)
          (historyRankScanTallies parent) [] (historyRankScanTallies vertices) (historyRankScanTallies remaining) [] reversed []))
      (historyRankScanCfg (some (.advance HistoryRankScanChild.main))
        (historyRankScanTapes rest [] (raw.map historyRankScanWire) (historyRankScanTallies vertices)
          (historyRankScanTallies (remaining-1)) [] reversed []))
      (label+parent+2*vertices+2*(remaining-1)+9) := by
  let size := historyRankScanTallies vertices
  let depth := historyRankScanTallies (remaining-1)
  let carry := historyRankScanTallies parent
  let packet := historyRankScanTallies label
  let live := packet++historyRankScanBoundary::rest
  let raw := encodeSteinerUnaryHistoryRankAdvance ⟨remaining-1,vertices,parent,label⟩
  let withLabel := historyRankScanWire none::packet
  let withParent := historyRankScanWire none::(carry++withLabel)
  let withSize := size++withParent
  let withDelimiter := historyRankScanWire (some false)::withSize
  let before := historyRankScanTapes live carry [] size (historyRankScanTallies remaining) [] reversed []
  let decremented := historyRankScanTapes live carry [] size depth [] reversed []
  let saved := historyRankScanTapes rest carry withLabel size depth [] reversed []
  let joined := historyRankScanTapes rest [] withParent size depth [] reversed []
  let sized := historyRankScanTapes rest [] withSize size depth [] reversed []
  let stamped := historyRankScanTapes rest [] withDelimiter size depth [] reversed []
  let ready := historyRankScanTapes rest [] (raw.map historyRankScanWire) size depth [] reversed []
  have peek : HistoryRankScanRun (historyRankScanCfg (some .peek) before) (historyRankScanCfg (some .decrement) before) 1 := by
    have present : live ≠ [] := by simp [live]
    cases shape : live with
    | nil => contradiction
    | cons first tail =>
      unfold before
      rw [shape]
      exact historyRankScanPeekPresent first tail carry size (historyRankScanTallies remaining) reversed
  have decrement := historyRankScanDecrement remaining live carry size reversed
  let readLabel := historyRankScanTransfer .readLabel
  have labelShape : readLabel.afterTapes packet (historyRankScanBoundary::rest) decremented = saved := by
    change Function.update (Function.update decremented (11 : Fin 17)
      ([historyRankScanWire none]++packet.reverse++decremented 11)) 0 rest = _
    have vacant : decremented 11 = [] := rfl
    rw [vacant,List.append_nil,List.singleton_append]
    simp only [packet,List.reverse_replicate]
    funext port
    fin_cases port <;> rfl
  let feedParent := historyRankScanTransfer .feedParent
  have parentShape : feedParent.afterTapes carry [] saved = joined := by
    change Function.update (Function.update saved (11 : Fin 17)
      ([historyRankScanWire none]++carry.reverse++saved 11)) 10 [] = _
    have there : saved 11 = withLabel := rfl
    rw [there,List.append_assoc,List.singleton_append]
    simp only [carry,List.reverse_replicate]
    funext port
    fin_cases port <;> rfl
  have sizeShape : Function.update joined (historyRankScanCopyPart .size).destination (size.reverse++
      joined (historyRankScanCopyPart .size).destination) = sized := by
    change Function.update joined (11 : Fin 17) (size.reverse++joined 11) = _
    have there : joined 11 = withParent := rfl
    rw [there]
    simp only [size,List.reverse_replicate]
    funext port
    fin_cases port <;> rfl
  have stamp : HistoryRankScanRun (historyRankScanCfg (some .countDelimiter) sized)
      (historyRankScanCfg (some (.copy .depth)) stamped) 1 := by
    apply historyRankScanOne
    change some (TM2.stepAux (historyRankScanProgram .countDelimiter) historyRankScanInitial sized) = _
    apply congrArg some
    apply congrArg (TM2.Cfg.mk (some (HistoryRankScanLabel.copy .depth)) historyRankScanInitial)
    funext port
    fin_cases port <;> rfl
  have depthShape : Function.update stamped (historyRankScanCopyPart .depth).destination (depth.reverse++
      stamped (historyRankScanCopyPart .depth).destination) = ready := by
    change Function.update stamped (11 : Fin 17) (depth.reverse++stamped 11) = _
    have there : stamped 11 = withDelimiter := rfl
    rw [there]
    unfold ready raw
    rw [historyRankScanChildFrame]
    simp only [depth,List.reverse_replicate]
    funext port
    fin_cases port <;> rfl
  have read := historyRankScanSplit readLabel rfl label rest decremented saved rfl rfl labelShape rfl
  have feed := historyRankScanMoveAll feedParent rfl carry saved joined rfl rfl parentShape rfl
  have readSize := historyRankScanCopyRun .size vertices joined sized rfl rfl sizeShape
  have readDepth := historyRankScanCopyRun .depth (remaining-1) stamped ready rfl rfl depthShape
  have run := historyRankScanThen
    (historyRankScanThen (historyRankScanThen (historyRankScanThen peek decrement) read) feed)
    (historyRankScanThen readSize (historyRankScanThen stamp readDepth))
  refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
  change 1+1+(label+1)+(carry.length+1)+(2*vertices+2+(1+(2*(remaining-1)+2))) ≤
    label+parent+2*vertices+2*(remaining-1)+9
  simp only [carry,List.length_replicate]
  omega

private noncomputable def historyRankScanCallRun (h vertices remaining parent label : ℕ) (within : remaining-1 ≤ h)
    (rest reversed : List HistoryRankScanSymbol) :
    let input : SteinerHistoryRankAdvanceInput := ⟨remaining-1,vertices,parent,label⟩
    let raw := encodeSteinerUnaryHistoryRankAdvance input
    let next := steinerHistoryRankAdvance input
    HistoryRankScanRun
      (historyRankScanCfg (some (.advance HistoryRankScanChild.main))
        (historyRankScanTapes rest [] (raw.map historyRankScanWire) (historyRankScanTallies vertices)
          (historyRankScanTallies (remaining-1)) [] reversed []))
      (historyRankScanCfg (some (.copy .rank))
        (historyRankScanTapes rest (historyRankScanTallies next) [] (historyRankScanTallies vertices)
          (historyRankScanTallies (remaining-1)) [] reversed []))
      ((steinerUnaryHistoryRankAdvanceClock h).eval raw.length) := by
  let input : SteinerHistoryRankAdvanceInput := ⟨remaining-1,vertices,parent,label⟩
  let raw := encodeSteinerUnaryHistoryRankAdvance input
  let reply := steinerUnaryHistoryRankAdvanceAnswer input
  let size := historyRankScanTallies vertices
  let depth := historyRankScanTallies (remaining-1)
  let passive := historyRankScanTapes rest [] [] size depth [] reversed []
  let returned := HistoryRankScanLabel.copy HistoryRankScanCopy.rank
  have vacant (port : Fin 11) : passive (historyRankScanSlots port) = [] := by
    fin_cases port <;> rfl
  have first := StackIndexEmbedding.mountedReturn_mappedSingleton historyRankScanSlots historyRankScanTag returned passive vacant
    (initList HistoryRankScanChild raw) 0 raw (.advance HistoryRankScanChild.main) historyRankScanInitial rfl rfl (fun _ => rfl)
  have last := StackIndexEmbedding.mountedReturn_mappedSingleton historyRankScanSlots historyRankScanTag returned passive vacant
    (haltList HistoryRankScanChild reply) 10 reply returned historyRankScanInitial rfl rfl (fun _ => rfl)
  have child : TM2OutputsInTime HistoryRankScanChild raw (some reply) ((steinerUnaryHistoryRankAdvanceClock h).eval raw.length) :=
    steinerUnaryHistoryRankAdvanceMachine_run h input within
  have run := StackIndexEmbedding.mountedReturn_run historyRankScanSlots historyRankScanTag returned passive
    (base := HistoryRankScanChild.m) (host := historyRankScanProgram) (fun _ => rfl) child
  rw [first,last] at run
  have shape : reply.map historyRankScanWire = historyRankScanTallies (steinerHistoryRankAdvance input) := by
    change (List.replicate (steinerHistoryRankAdvance input) (some true)).map historyRankScanWire = _
    rw [List.map_replicate]
  have feed : Function.update passive (historyRankScanSlots (0 : Fin 11)) (raw.map historyRankScanTag.writeSymbol) =
      historyRankScanTapes rest [] (raw.map historyRankScanWire) size depth [] reversed [] := by
    funext port
    fin_cases port <;> rfl
  have take : Function.update passive (historyRankScanSlots (10 : Fin 11)) (reply.map historyRankScanTag.writeSymbol) =
      historyRankScanTapes rest (historyRankScanTallies (steinerHistoryRankAdvance input)) [] size depth [] reversed [] := by
    change Function.update passive (10 : Fin 17) (reply.map historyRankScanWire) = _
    rw [shape]
    funext port
    fin_cases port <;> rfl
  rw [feed,take] at run
  exact run

private def historyRankScanKeepRun (rank : ℕ) (rest size depth reversed : List HistoryRankScanSymbol) :
    HistoryRankScanRun
      (historyRankScanCfg (some (.copy .rank))
        (historyRankScanTapes rest (historyRankScanTallies rank) [] size depth [] reversed []))
      (historyRankScanCfg (some .peek)
        (historyRankScanTapes rest (historyRankScanTallies rank) [] size depth []
          ((historyRankScanTallies rank++[historyRankScanBoundary]).reverse++reversed) []))
      (2*rank+3) := by
  let word := historyRankScanTallies rank
  let before := historyRankScanTapes rest word [] size depth [] reversed []
  let copied := historyRankScanTapes rest word [] size depth [] (word.reverse++reversed) []
  have shape : Function.update before (historyRankScanCopyPart .rank).destination
      (word.reverse++before (historyRankScanCopyPart .rank).destination) = copied := by
    funext port
    fin_cases port <;> rfl
  have copy := historyRankScanCopyRun .rank rank before copied rfl rfl shape
  have mark : HistoryRankScanRun (historyRankScanCfg (some .mark) copied)
      (historyRankScanCfg (some .peek)
        (historyRankScanTapes rest word [] size depth [] ((word++[historyRankScanBoundary]).reverse++reversed) [])) 1 := by
    apply historyRankScanOne
    change some (TM2.stepAux (historyRankScanProgram .mark) historyRankScanInitial copied) = _
    apply congrArg some
    apply congrArg (TM2.Cfg.mk (some HistoryRankScanLabel.peek) historyRankScanInitial)
    rw [List.reverse_append,List.reverse_singleton,List.singleton_append]
    funext port
    fin_cases port <;> rfl
  have run := historyRankScanThen copy mark
  refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
  omega

private noncomputable def historyRankScanRowRun (h vertices remaining parent label : ℕ) (within : remaining ≤ h)
    (rest reversed : List HistoryRankScanSymbol) :
    let input : SteinerHistoryRankAdvanceInput := ⟨remaining-1,vertices,parent,label⟩
    let next := steinerHistoryRankAdvance input
    HistoryRankScanRun
      (historyRankScanCfg (some .peek)
        (historyRankScanTapes (historyRankScanTallies label++historyRankScanBoundary::rest)
          (historyRankScanTallies parent) [] (historyRankScanTallies vertices) (historyRankScanTallies remaining) [] reversed []))
      (historyRankScanCfg (some .peek)
        (historyRankScanTapes rest (historyRankScanTallies next) [] (historyRankScanTallies vertices)
          (historyRankScanTallies (remaining-1)) []
          ((historyRankScanTallies next++[historyRankScanBoundary]).reverse++reversed) []))
      ((steinerUnaryHistoryRankAdvanceClock h).eval (encodeSteinerUnaryHistoryRankAdvance input).length+
        label+parent+2*vertices+2*(remaining-1)+2*next+12) := by
  let input : SteinerHistoryRankAdvanceInput := ⟨remaining-1,vertices,parent,label⟩
  let next := steinerHistoryRankAdvance input
  let raw := encodeSteinerUnaryHistoryRankAdvance input
  have prepare := historyRankScanPrepareRun vertices remaining parent label rest reversed
  have advance := historyRankScanCallRun h vertices remaining parent label (by omega) rest reversed
  have keep := historyRankScanKeepRun next rest (historyRankScanTallies vertices) (historyRankScanTallies (remaining-1)) reversed
  have run := historyRankScanThen (historyRankScanThen prepare advance) keep
  refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
  change label+parent+2*vertices+2*(remaining-1)+9+(steinerUnaryHistoryRankAdvanceClock h).eval raw.length+(2*next+3) ≤
    (steinerUnaryHistoryRankAdvanceClock h).eval raw.length+label+parent+2*vertices+2*(remaining-1)+2*next+12
  omega

private def historyRankScanEraseRun (field : HistoryRankScanCopy) (word : List HistoryRankScanSymbol)
    (tapes : Fin 17 → List HistoryRankScanSymbol) (empty : tapes (historyRankScanFieldPort field) = []) :
    HistoryRankScanRun
      (historyRankScanCfg (some (.erase field)) (Function.update tapes (historyRankScanFieldPort field) word))
      (historyRankScanCfg (some (historyRankScanEraseNext field)) tapes) (word.length+1) := by
  let port := historyRankScanFieldPort field
  induction word with
  | nil =>
    apply historyRankScanOne
    change some (TM2.stepAux (historyRankScanProgram (.erase field)) historyRankScanInitial (Function.update tapes port [])) = _
    have clean : Function.update tapes port [] = tapes :=
      (congrArg (Function.update tapes port) empty.symm).trans (Function.update_eq_self ..)
    rw [historyRankScanProgram,historyRankScanPop,TM2.stepAux,show historyRankScanFieldPort field = port from rfl,
      Function.update_self,List.head?_nil,List.tail_nil]
    rw [Function.update_idem,clean]
    rfl
  | cons first rest ih =>
    have erase : HistoryRankScanRun
        (historyRankScanCfg (some (.erase field)) (Function.update tapes port (first::rest)))
        (historyRankScanCfg (some (.erase field)) (Function.update tapes port rest)) 1 := by
      apply historyRankScanOne
      change some (TM2.stepAux (historyRankScanProgram (.erase field)) historyRankScanInitial
        (Function.update tapes port (first::rest))) = _
      rw [historyRankScanProgram,historyRankScanPop,TM2.stepAux,show historyRankScanFieldPort field = port from rfl,
        Function.update_self,List.head?_cons,List.tail_cons,Function.update_idem]
      rfl
    have run := historyRankScanThen erase ih
    refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
    simp only [List.length_cons]
    omega

private def historyRankScanFinish (vertices remaining parent : ℕ) (reversed : List HistoryRankScanSymbol) :
    HistoryRankScanRun
      (historyRankScanCfg (some .peek)
        (historyRankScanTapes [] (historyRankScanTallies parent) [] (historyRankScanTallies vertices)
          (historyRankScanTallies remaining) [] reversed []))
      (haltList steinerUnaryHistoryRankScanMachine reversed.reverse)
      (vertices+remaining+parent+reversed.length+5) := by
  let size := historyRankScanTallies vertices
  let depth := historyRankScanTallies remaining
  let rank := historyRankScanTallies parent
  let before := historyRankScanTapes [] rank [] size depth [] reversed []
  let unsized := historyRankScanTapes [] rank [] [] depth [] reversed []
  let undepth := historyRankScanTapes [] rank [] [] [] [] reversed []
  let ready := historyRankScanTapes [] [] [] [] [] [] reversed []
  have start : HistoryRankScanRun (historyRankScanCfg (some .peek) before)
      (historyRankScanCfg (some (.erase .size)) before) 1 := by
    apply historyRankScanOne
    rfl
  have clearSize := historyRankScanEraseRun .size size unsized rfl
  have clearDepth := historyRankScanEraseRun .depth depth undepth rfl
  have clearRank := historyRankScanEraseRun .rank rank ready rfl
  have sizeShape : Function.update unsized (historyRankScanFieldPort .size) size = before := by
    funext port
    fin_cases port <;> rfl
  have depthShape : Function.update undepth (historyRankScanFieldPort .depth) depth = unsized := by
    funext port
    fin_cases port <;> rfl
  have rankShape : Function.update ready (historyRankScanFieldPort .rank) rank = undepth := by
    funext port
    fin_cases port <;> rfl
  rw [sizeShape] at clearSize
  rw [depthShape] at clearDepth
  rw [rankShape] at clearRank
  let part := historyRankScanTransfer .reverse
  have shape : part.afterTapes reversed [] ready = (haltList steinerUnaryHistoryRankScanMachine reversed.reverse).stk := by
    change Function.update (Function.update ready (16 : Fin 17) ([]++reversed.reverse++ready 16)) 15 [] = _
    have vacant : ready 16 = [] := rfl
    rw [vacant,List.nil_append,List.append_nil]
    funext port
    fin_cases port <;> rfl
  have finish := historyRankScanMoveAll part rfl reversed ready
    (haltList steinerUnaryHistoryRankScanMachine reversed.reverse).stk rfl rfl shape rfl
  have run := historyRankScanThen
    (historyRankScanThen (historyRankScanThen (historyRankScanThen start clearSize) clearDepth) clearRank) finish
  refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
  change 1+(size.length+1)+(depth.length+1)+(rank.length+1)+(reversed.length+1) ≤
    vertices+remaining+parent+reversed.length+5
  simp only [size,depth,rank,List.length_replicate]
  omega

private theorem historyRankScanAdvanceLength (vertices remaining parent label : ℕ) :
    (encodeSteinerUnaryHistoryRankAdvance ⟨remaining,vertices,parent,label⟩).length =
      remaining+vertices+parent+label+3 := by
  have lengths := congrArg List.length (historyRankScanChildFrame vertices remaining parent label)
  simp only [List.length_map,List.length_append,List.length_cons,List.length_replicate] at lengths
  omega

private theorem historyRankScanInputLength (vertices height : ℕ) (labels : List ℕ) :
    (encodeSteinerUnaryHistoryRankScan vertices height labels).length =
      vertices+height+2+(encodeSteinerUnaryHistoryRankWords labels).length := by
  simp only [encodeSteinerUnaryHistoryRankScan,List.length_append,List.length_cons,List.length_replicate]
  omega

private theorem historyRankScanCount_le (labels : List ℕ) : labels.length ≤ (encodeSteinerUnaryHistoryRankWords labels).length := by
  induction labels with
  | nil => exact Nat.zero_le _
  | cons label labels ih =>
    rw [historyRankScanWords_length_cons,List.length_cons]
    omega

private def historyRankScanLimit (h X : ℕ) : ℕ := ((X+1)^h+1)*X

private theorem historyRankScanBudgetStep (h X vertices remaining parent label : ℕ) (rest : List ℕ)
    (height : remaining ≤ h) (size : vertices ≤ X)
    (budget : parent+((X+1)^h+1)*(encodeSteinerUnaryHistoryRankWords (label::rest)).length ≤ historyRankScanLimit h X) :
    steinerHistoryRankAdvance ⟨remaining-1,vertices,parent,label⟩+
      ((X+1)^h+1)*(encodeSteinerUnaryHistoryRankWords rest).length ≤ historyRankScanLimit h X := by
  let block := heightLexBlockCount vertices (remaining-1)
  let M := (X+1)^h
  have step : block ≤ M := (heightLexBlockCount_le_pow vertices (remaining-1)).trans
    ((Nat.pow_le_pow_left (Nat.add_le_add_right size 1) _).trans (Nat.pow_le_pow_right (by omega) (by omega)))
  have products : label*block ≤ label*M := Nat.mul_le_mul_left _ step
  have input : (encodeSteinerUnaryHistoryRankWords (label::rest)).length =
      label+1+(encodeSteinerUnaryHistoryRankWords rest).length := historyRankScanWords_length_cons _ _
  have payment : (M+1)*label = label*M+label := by ring
  change parent+(M+1)*(encodeSteinerUnaryHistoryRankWords (label::rest)).length ≤ _ at budget
  rw [input,Nat.mul_add,Nat.mul_add,payment,Nat.mul_one] at budget
  change parent+label*block+1+(M+1)*(encodeSteinerUnaryHistoryRankWords rest).length ≤ _
  omega

private theorem historyRankScanPolyMono (p : Polynomial ℕ) : Monotone p.eval := by
  intro a b fits
  change p.eval a ≤ p.eval b
  rw [Polynomial.eval_eq_sum_range,Polynomial.eval_eq_sum_range]
  exact Finset.sum_le_sum (fun _ _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left fits _))

private noncomputable def historyRankScanRowBudget (h X : ℕ) : ℕ :=
  let K := historyRankScanLimit h X
  (steinerUnaryHistoryRankAdvanceClock h).eval (2*X+K+3)+4*X+3*K+12

private theorem historyRankScanReverseCons (first : ℕ) (rest : List ℕ) (reversed : List HistoryRankScanSymbol) :
    (encodeSteinerUnaryHistoryRankWords (first::rest)).reverse++reversed =
      (encodeSteinerUnaryHistoryRankWords rest).reverse++
        ((historyRankScanTallies first++[historyRankScanBoundary]).reverse++reversed) := by
  simp only [historyRankScanWords_cons,List.reverse_append,List.reverse_cons,List.reverse_nil,List.append_assoc,
    List.cons_append,List.nil_append]

private noncomputable def historyRankScanLoop (h X vertices remaining parent : ℕ) (labels : List ℕ)
    (reversed : List HistoryRankScanSymbol) (height : remaining ≤ h) (dimensions : vertices+remaining ≤ X)
    (input : (encodeSteinerUnaryHistoryRankWords labels).length ≤ X)
    (budget : parent+((X+1)^h+1)*(encodeSteinerUnaryHistoryRankWords labels).length ≤ historyRankScanLimit h X) :
    let result := (encodeSteinerUnaryHistoryRankWords (historyRankScanValues vertices remaining parent labels)).reverse++reversed
    HistoryRankScanRun
      (historyRankScanCfg (some .peek)
        (historyRankScanTapes (encodeSteinerUnaryHistoryRankWords labels) (historyRankScanTallies parent) []
          (historyRankScanTallies vertices) (historyRankScanTallies remaining) [] reversed []))
      (haltList steinerUnaryHistoryRankScanMachine result.reverse)
      (labels.length*historyRankScanRowBudget h X+X+historyRankScanLimit h X+result.length+5) := by
  induction labels generalizing remaining parent reversed with
  | nil =>
    have finish := historyRankScanFinish vertices remaining parent reversed
    change parent+(0 : ℕ) ≤ historyRankScanLimit h X at budget
    change HistoryRankScanRun
      (historyRankScanCfg (some .peek) (historyRankScanTapes [] (historyRankScanTallies parent) []
        (historyRankScanTallies vertices) (historyRankScanTallies remaining) [] reversed []))
      (haltList steinerUnaryHistoryRankScanMachine reversed.reverse)
      (0*historyRankScanRowBudget h X+X+historyRankScanLimit h X+reversed.length+5)
    refine ⟨finish.toEvalsTo,finish.steps_le_m.trans ?_⟩
    simp only [Nat.zero_mul,Nat.zero_add]
    omega
  | cons label rest ih =>
    let K := historyRankScanLimit h X
    let next := steinerHistoryRankAdvance ⟨remaining-1,vertices,parent,label⟩
    let unread := encodeSteinerUnaryHistoryRankWords rest
    let keep := (historyRankScanTallies next++[historyRankScanBoundary]).reverse++reversed
    have labelLength : (encodeSteinerUnaryHistoryRankWords (label::rest)).length = label+1+unread.length :=
      historyRankScanWords_length_cons label rest
    have pastFits : parent ≤ K := (Nat.le_add_right ..).trans budget
    have remainingFits : unread.length ≤ X := by omega
    have labelFits : label ≤ X := by omega
    have nextBudget : next+((X+1)^h+1)*unread.length ≤ K :=
      historyRankScanBudgetStep h X vertices remaining parent label rest height (by omega) budget
    have nextFits : next ≤ K := (Nat.le_add_right ..).trans nextBudget
    let raw := encodeSteinerUnaryHistoryRankAdvance ⟨remaining-1,vertices,parent,label⟩
    have rawLength : raw.length = remaining-1+vertices+parent+label+3 :=
      historyRankScanAdvanceLength vertices (remaining-1) parent label
    have rawFits : raw.length ≤ 2*X+K+3 := by omega
    have monotone := historyRankScanPolyMono (steinerUnaryHistoryRankAdvanceClock h) rawFits
    have fee : (steinerUnaryHistoryRankAdvanceClock h).eval raw.length+
        label+parent+2*vertices+2*(remaining-1)+2*next+12 ≤ historyRankScanRowBudget h X := by
      change (steinerUnaryHistoryRankAdvanceClock h).eval raw.length ≤
        (steinerUnaryHistoryRankAdvanceClock h).eval (2*X+K+3) at monotone
      change _ ≤ (steinerUnaryHistoryRankAdvanceClock h).eval (2*X+K+3)+4*X+3*K+12
      omega
    have one := historyRankScanRowRun h vertices remaining parent label height unread reversed
    have subsequent := ih (remaining-1) next keep (by omega) (by omega) remainingFits nextBudget
    have composed := historyRankScanThen one subsequent
    let later := encodeSteinerUnaryHistoryRankWords (historyRankScanValues vertices (remaining-1) next rest)
    change HistoryRankScanRun
      (historyRankScanCfg (some .peek)
        (historyRankScanTapes (encodeSteinerUnaryHistoryRankWords (label::rest)) (historyRankScanTallies parent) []
          (historyRankScanTallies vertices) (historyRankScanTallies remaining) [] reversed []))
      (haltList steinerUnaryHistoryRankScanMachine
        ((encodeSteinerUnaryHistoryRankWords (next::historyRankScanValues vertices (remaining-1) next rest)).reverse++reversed).reverse)
      ((rest.length+1)*historyRankScanRowBudget h X+X+K+
        ((encodeSteinerUnaryHistoryRankWords (next::historyRankScanValues vertices (remaining-1) next rest)).reverse++reversed).length+5)
    rw [historyRankScanWords_cons label rest,historyRankScanReverseCons]
    refine ⟨composed.toEvalsTo,composed.steps_le_m.trans ?_⟩
    change ((steinerUnaryHistoryRankAdvanceClock h).eval raw.length+label+parent+2*vertices+2*(remaining-1)+2*next+12)+
        (rest.length*historyRankScanRowBudget h X+X+K+(later.reverse++keep).length+5) ≤
      (rest.length+1)*historyRankScanRowBudget h X+X+K+(later.reverse++keep).length+5
    rw [Nat.add_mul,Nat.one_mul]
    omega

private theorem historyRankScanLength (h X vertices remaining parent : ℕ) (labels : List ℕ)
    (height : remaining ≤ h) (size : vertices ≤ X)
    (budget : parent+((X+1)^h+1)*(encodeSteinerUnaryHistoryRankWords labels).length ≤ historyRankScanLimit h X) :
    (encodeSteinerUnaryHistoryRankWords (historyRankScanValues vertices remaining parent labels)).length ≤
      labels.length*(historyRankScanLimit h X+1) := by
  induction labels generalizing remaining parent with
  | nil => exact Nat.zero_le _
  | cons label rest ih =>
    let next := steinerHistoryRankAdvance ⟨remaining-1,vertices,parent,label⟩
    let K := historyRankScanLimit h X
    have nextBudget : next+((X+1)^h+1)*(encodeSteinerUnaryHistoryRankWords rest).length ≤ K :=
      historyRankScanBudgetStep h X vertices remaining parent label rest height size budget
    have nextFits : next ≤ K := (Nat.le_add_right ..).trans nextBudget
    have restFits := ih (remaining-1) next (by omega) nextBudget
    change (encodeSteinerUnaryHistoryRankWords (historyRankScanValues vertices (remaining-1) next rest)).length ≤
      rest.length*(K+1) at restFits
    change (encodeSteinerUnaryHistoryRankWords (next::historyRankScanValues vertices (remaining-1) next rest)).length ≤
      (rest.length+1)*(K+1)
    rw [historyRankScanWords_length_cons,Nat.add_mul,Nat.one_mul]
    omega

private noncomputable def historyRankScanLimitPoly (h : ℕ) : Polynomial ℕ :=
  ((Polynomial.X+Polynomial.C 1)^h+Polynomial.C 1)*Polynomial.X

private theorem historyRankScanLimitPoly_eval (h X : ℕ) : (historyRankScanLimitPoly h).eval X = historyRankScanLimit h X := by
  simp only [historyRankScanLimitPoly,historyRankScanLimit,Polynomial.eval_mul,Polynomial.eval_add,Polynomial.eval_pow,
    Polynomial.eval_C,Polynomial.eval_X]

/-- A polynomial bound for the unary rank records at each fixed height. -/
noncomputable def steinerUnaryHistoryRankScanFrame (h : ℕ) : Polynomial ℕ :=
  Polynomial.X*(historyRankScanLimitPoly h+Polynomial.C 1)

/-- The clock includes the rank updates, rank copies, and final reversal of the output records. -/
noncomputable def steinerUnaryHistoryRankScanClock (h : ℕ) : Polynomial ℕ :=
  let X : Polynomial ℕ := Polynomial.X
  let K := historyRankScanLimitPoly h
  X*((steinerUnaryHistoryRankAdvanceClock h).comp (Polynomial.C 2*X+K+Polynomial.C 3)+
    Polynomial.C 4*X+Polynomial.C 3*K+Polynomial.C 12)+
    Polynomial.C 2*X+K+steinerUnaryHistoryRankScanFrame h+Polynomial.C 5

theorem steinerUnaryHistoryRankScanAnswer_length_le (vertices height : ℕ) (labels : List ℕ) :
    (steinerUnaryHistoryRankScanAnswer vertices height labels).length ≤
      (steinerUnaryHistoryRankScanFrame height).eval (encodeSteinerUnaryHistoryRankScan vertices height labels).length := by
  let X := (encodeSteinerUnaryHistoryRankScan vertices height labels).length
  let stream := (encodeSteinerUnaryHistoryRankWords labels).length
  have length : X = vertices+height+2+stream := historyRankScanInputLength vertices height labels
  have streamFits : stream ≤ X := by omega
  have budget : 0+((X+1)^height+1)*stream ≤ historyRankScanLimit height X := by
    rw [Nat.zero_add,historyRankScanLimit]
    exact Nat.mul_le_mul_left _ streamFits
  have bounded := historyRankScanLength height X vertices height 0 labels le_rfl (by omega) budget
  have countFits := (historyRankScanCount_le labels).trans streamFits
  have pay := Nat.mul_le_mul_right (historyRankScanLimit height X+1) countFits
  change _ ≤ (steinerUnaryHistoryRankScanFrame height).eval X
  simp only [steinerUnaryHistoryRankScanFrame,Polynomial.eval_mul,Polynomial.eval_add,Polynomial.eval_X,
    Polynomial.eval_C,historyRankScanLimitPoly_eval]
  exact bounded.trans pay

/-- Execute the prefix scan within the fixed-height clock on every framed list of labels. -/
noncomputable def steinerUnaryHistoryRankScanMachine_run (vertices height : ℕ) (labels : List ℕ) :
    let raw := encodeSteinerUnaryHistoryRankScan vertices height labels
    TM2OutputsInTime steinerUnaryHistoryRankScanMachine raw
      (some (steinerUnaryHistoryRankScanAnswer vertices height labels)) ((steinerUnaryHistoryRankScanClock height).eval raw.length) := by
  let raw := encodeSteinerUnaryHistoryRankScan vertices height labels
  let X := raw.length
  let stream := (encodeSteinerUnaryHistoryRankWords labels).length
  let output := steinerUnaryHistoryRankScanAnswer vertices height labels
  have length : X = vertices+height+2+stream := historyRankScanInputLength vertices height labels
  have dimensions : vertices+height ≤ X := by omega
  have streamFits : stream ≤ X := by omega
  have budget : 0+((X+1)^height+1)*stream ≤ historyRankScanLimit height X := by
    rw [Nat.zero_add,historyRankScanLimit]
    exact Nat.mul_le_mul_left _ streamFits
  have loop := historyRankScanLoop height X vertices height 0 labels [] le_rfl dimensions streamFits budget
  change HistoryRankScanRun
    (historyRankScanCfg (some .peek)
      (historyRankScanTapes (encodeSteinerUnaryHistoryRankWords labels) [] [] (historyRankScanTallies vertices)
        (historyRankScanTallies height) [] [] []))
    (haltList steinerUnaryHistoryRankScanMachine (output.reverse++[]).reverse)
    (labels.length*historyRankScanRowBudget height X+X+historyRankScanLimit height X+(output.reverse++[]).length+5) at loop
  rw [List.append_nil,List.reverse_reverse,List.length_reverse] at loop
  have run := historyRankScanThen (historyRankScanSaveRun vertices height labels) loop
  have initial : initList steinerUnaryHistoryRankScanMachine raw =
      historyRankScanCfg (some (.move .saveSize)) (historyRankScanTapes raw [] [] [] [] [] [] []) := by
    apply congrArg (TM2.Cfg.mk (some (HistoryRankScanLabel.move .saveSize)) historyRankScanInitial)
    funext port
    fin_cases port <;> rfl
  change EvalsToInTime _ (initList steinerUnaryHistoryRankScanMachine raw) (some (haltList _ output)) _
  rw [initial]
  refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
  have countFits := (historyRankScanCount_le labels).trans streamFits
  have pay : labels.length*historyRankScanRowBudget height X ≤ X*historyRankScanRowBudget height X :=
    Nat.mul_le_mul_right _ countFits
  have width : output.length ≤ (steinerUnaryHistoryRankScanFrame height).eval X :=
    steinerUnaryHistoryRankScanAnswer_length_le vertices height labels
  change vertices+height+2+(labels.length*historyRankScanRowBudget height X+X+historyRankScanLimit height X+output.length+5) ≤
    (steinerUnaryHistoryRankScanClock height).eval X
  simp only [steinerUnaryHistoryRankScanClock,Polynomial.eval_mul,Polynomial.eval_add,Polynomial.eval_C,Polynomial.eval_X,
    Polynomial.eval_comp,historyRankScanLimitPoly_eval]
  change _ ≤ X*historyRankScanRowBudget height X+2*X+historyRankScanLimit height X+
    (steinerUnaryHistoryRankScanFrame height).eval X+5
  omega

noncomputable def steinerUnaryHistoryRankScanMachine_polytime (height : ℕ) :
    TM2ComputableInPolyTime
      (fun input : ℕ × List ℕ => encodeSteinerUnaryHistoryRankScan input.1 height input.2)
      id (fun input => steinerUnaryHistoryRankScanAnswer input.1 height input.2) where
  tm := steinerUnaryHistoryRankScanMachine
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time := steinerUnaryHistoryRankScanClock height
  outputsFun input := by
    simpa only [Equiv.refl,id_eq,List.map_id_fun] using steinerUnaryHistoryRankScanMachine_run input.1 height input.2

private theorem historyRankScanValues_length (n remaining parent : ℕ) (labels : List ℕ) :
    (historyRankScanValues n remaining parent labels).length = labels.length := by
  induction labels generalizing remaining parent with
  | nil => rfl
  | cons label rest ih => simp only [historyRankScanValues,List.length_cons,ih]

private theorem historyRankScanValues_get {n h : ℕ} (node : HeightNode (Fin n) h) (start index : ℕ)
    (fits : start+index < node.val.length) :
    let rank := fun depth => (heightNodeLexIndex (Equiv.refl (Fin n)) h (steinerHeightNodePrefix node depth)).val
    (historyRankScanValues n (h-start) (rank start) ((node.val.drop start).map Fin.val))[index]? =
      some (rank (start+index+1)) := by
  let rank := fun depth => (heightNodeLexIndex (Equiv.refl (Fin n)) h (steinerHeightNodePrefix node depth)).val
  induction index generalizing start with
  | zero =>
    have available : start < node.val.length := by omega
    have exactRank : steinerHistoryRankAdvance ⟨h-start-1,n,rank start,node.val[start].val⟩ = rank (start+1) :=
      steinerHistoryRankAdvance_prefix node start available
    change (historyRankScanValues n (h-start) (rank start) ((node.val.drop start).map Fin.val))[0]? = _
    rw [List.drop_eq_getElem_cons available,List.map_cons,historyRankScanValues,exactRank]
    rfl
  | succ index ih =>
    have available : start < node.val.length := by omega
    have exactRank : steinerHistoryRankAdvance ⟨h-start-1,n,rank start,node.val[start].val⟩ = rank (start+1) :=
      steinerHistoryRankAdvance_prefix node start available
    change (historyRankScanValues n (h-start) (rank start) ((node.val.drop start).map Fin.val))[index+1]? = _
    rw [List.drop_eq_getElem_cons available,List.map_cons,historyRankScanValues,exactRank,List.getElem?_cons_succ]
    rw [show h-start-1 = h-(start+1) by omega]
    have later := ih (start+1) (by omega)
    rw [show start+1+index = start+(index+1) by omega] at later
    exact later

/-- The native scan's rank list agrees with the canonical ranks of all nonroot prefixes. -/
theorem steinerHistoryPrefixRanks_exact {n h : ℕ} (node : HeightNode (Fin n) h) :
    steinerHistoryPrefixRanks n h (node.val.map Fin.val) =
      (List.range node.val.length).map (fun depth =>
        (heightNodeLexIndex (Equiv.refl (Fin n)) h (steinerHeightNodePrefix node (depth+1))).val) := by
  apply List.ext_getElem?
  intro index
  by_cases fits : index < node.val.length
  · have scan := historyRankScanValues_get node 0 index (by omega)
    have rootRank : (heightNodeLexIndex (Equiv.refl (Fin n)) h (steinerHeightNodePrefix node 0)).val = 0 := by
      cases h <;> rfl
    change (historyRankScanValues n (h-0)
      (heightNodeLexIndex (Equiv.refl (Fin n)) h (steinerHeightNodePrefix node 0)).val
      ((node.val.drop 0).map Fin.val))[index]? = _ at scan
    rw [rootRank,Nat.sub_zero,List.drop_zero] at scan
    simp only [Nat.zero_add] at scan
    rw [steinerHistoryPrefixRanks,scan,List.getElem?_map,List.getElem?_range fits]
    rfl
  · have bound : node.val.length ≤ index := Nat.le_of_not_gt fits
    have left : (steinerHistoryPrefixRanks n h (node.val.map Fin.val)).length ≤ index := by
      simpa only [steinerHistoryPrefixRanks,historyRankScanValues_length,List.length_map] using bound
    rw [List.getElem?_eq_none left,List.getElem?_eq_none]
    simpa only [List.length_map,List.length_range] using bound

/-- The scan supplies the child-history fields of the exact copied capacity and seed addresses. -/
theorem steinerHistoryPrefixRanks_eq_addresses {n h : ℕ} (root : Fin n) (side : Bool) (node : HeightNode (Fin n) h) :
    steinerHistoryPrefixRanks n h (node.val.map Fin.val) = (steinerForestAncestorAddresses root side node).map
      SteinerForestAncestorAddress.historyRank := by
  rw [steinerHistoryPrefixRanks_exact]
  apply List.ext_getElem?
  intro index
  by_cases fits : index < node.val.length
  · simp only [List.getElem?_map,List.getElem?_range fits,steinerForestAncestorAddresses_getElem? root side node index fits]
    rfl
  · have bound : node.val.length ≤ index := Nat.le_of_not_gt fits
    have left : (List.range node.val.length).length ≤ index := by simpa only [List.length_range] using bound
    have right : (steinerForestAncestorAddresses root side node).length ≤ index := by
      simpa only [steinerForestAncestorAddresses_length] using bound
    simp only [List.getElem?_map,List.getElem?_eq_none left,List.getElem?_eq_none right,Option.map_none]

end OnlineReachabilityPreservers
