import Mathlib.Data.Fin.VecNotation
import OnlineReachabilityPreservers.SteinerBinarySignificantWidthMachine
import OnlineReachabilityPreservers.SteinerUnaryForestHistoryWidthStepMachine

/-! Compute one forest history step directly from the capacity and draw words. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

/-- The original tier state and the low-first capacity and draw words. -/
structure SteinerForestHistoryBitInput where
  sampleTier : ℕ
  tier : ℕ
  parent : ℕ
  capacity : List Bool
  draw : List Bool

private abbrev HistoryBitStepSymbol := Option Bool

private def historyBitStepHeader (input : SteinerForestHistoryBitInput) : List HistoryBitStepSymbol :=
  (encodeSteinerUnaryFactorProduct [input.sampleTier,input.tier,input.parent]).map some

/-- Separate the fixed unary header and the two low-first binary values. -/
def encodeSteinerUnaryForestHistoryBitStep (input : SteinerForestHistoryBitInput) : List (Option Bool) :=
  historyBitStepHeader input++none::(input.capacity.map some++none::input.draw.map some)

/-- Interpret the two binary values by their significant widths. -/
def SteinerForestHistoryBitInput.widthInput (input : SteinerForestHistoryBitInput) : SteinerForestHistoryWidthInput where
  sampleTier := input.sampleTier
  tier := input.tier
  parent := input.parent
  unitWidth := (binaryWordValue input.capacity).size
  seedWidth := (binaryWordValue input.draw).size

/-- The decision bit and the next code of the exact width recurrence. -/
def steinerUnaryForestHistoryBitStepAnswer (input : SteinerForestHistoryBitInput) : List (Option Bool) :=
  (steinerUnaryForestHistoryWidthStepAnswer input.widthInput).map some

private abbrev HistoryBitStepWidth := steinerBinarySignificantWidthMachine
private abbrev HistoryBitStepEvaluate := steinerUnaryForestHistoryWidthStepMachine
private instance : Fintype HistoryBitStepWidth.Λ := HistoryBitStepWidth.ΛFin
private instance : Fintype HistoryBitStepWidth.σ := HistoryBitStepWidth.σFin
private instance : Fintype HistoryBitStepEvaluate.Λ := HistoryBitStepEvaluate.ΛFin
private instance : Fintype HistoryBitStepEvaluate.σ := HistoryBitStepEvaluate.σFin

private inductive HistoryBitStepMove where
  | header | archiveCapacity | feedCapacity | holdCapacity
  | archiveDraw | feedDraw | writeDraw | writeCapacity | restoreHeader
  deriving DecidableEq

private instance : Fintype HistoryBitStepMove where
  elems := {.header,.archiveCapacity,.feedCapacity,.holdCapacity,.archiveDraw,.feedDraw,.writeDraw,.writeCapacity,.restoreHeader}
  complete := by intro part; cases part <;> simp

private inductive HistoryBitStepLabel where
  | move (part : HistoryBitStepMove)
  | width (capacityField : Bool) (label : HistoryBitStepWidth.Λ)
  | stampDraw | stampCapacity | evaluate (label : HistoryBitStepEvaluate.Λ) | finish
  deriving Fintype

private abbrev HistoryBitStepRegister := Option HistoryBitStepSymbol × HistoryBitStepWidth.σ × HistoryBitStepEvaluate.σ
private abbrev HistoryBitStepCode := StackMachineTag.Program (Fin 10) HistoryBitStepSymbol HistoryBitStepLabel HistoryBitStepRegister

private def historyBitStepRecord (symbol : Option HistoryBitStepSymbol) : HistoryBitStepRegister :=
  (symbol,HistoryBitStepWidth.initialState,HistoryBitStepEvaluate.initialState)
private def historyBitStepInitial := historyBitStepRecord none

private def historyBitStepWidthAfter (capacityField : Bool) : HistoryBitStepLabel :=
  if capacityField then .move .holdCapacity else .stampDraw

private def historyBitStepWidthTag (capacityField : Bool) :
    StackMachineTag Bool HistoryBitStepSymbol HistoryBitStepWidth.Λ HistoryBitStepLabel HistoryBitStepWidth.σ HistoryBitStepRegister where
  writeSymbol := some
  readSymbol := id
  writeLabel := .width capacityField
  writeRegister r := (none,r,HistoryBitStepEvaluate.initialState)
  readRegister r := r.2.1
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def historyBitStepEvaluateTag :
    StackMachineTag Bool HistoryBitStepSymbol HistoryBitStepEvaluate.Λ HistoryBitStepLabel HistoryBitStepEvaluate.σ HistoryBitStepRegister where
  writeSymbol := some
  readSymbol := id
  writeLabel := .evaluate
  writeRegister r := (none,HistoryBitStepWidth.initialState,r)
  readRegister r := r.2.2
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def historyBitStepWidthSlots : Fin 2 ↪ Fin 10 :=
  (Fin.castLEEmb (by decide)).trans (Equiv.swap (0 : Fin 10) 9).toEmbedding
private def historyBitStepEvaluateSlots : Fin 7 ↪ Fin 10 := Fin.castLEEmb (by decide)

private def historyBitStepMove (source destination : Fin 10) (distinct : source ≠ destination)
    (delimiter : Option HistoryBitStepSymbol) (part : HistoryBitStepMove) (next : HistoryBitStepLabel) :
    StackPrefixMove (Fin 10) HistoryBitStepSymbol HistoryBitStepLabel HistoryBitStepRegister where
  source := source
  destination := destination
  apart := distinct
  delimiter := delimiter
  insert := []
  again := .move part
  after := some next
  initial := historyBitStepInitial
  record := historyBitStepRecord
  read := Prod.fst
  read_record _ := rfl

private def historyBitStepTransfer : HistoryBitStepMove →
    StackPrefixMove (Fin 10) HistoryBitStepSymbol HistoryBitStepLabel HistoryBitStepRegister
  | .header => historyBitStepMove 0 7 (by decide) (some none) .header (.move .archiveCapacity)
  | .archiveCapacity => historyBitStepMove 0 8 (by decide) (some none) .archiveCapacity (.move .feedCapacity)
  | .feedCapacity => historyBitStepMove 8 9 (by decide) none .feedCapacity (.width true HistoryBitStepWidth.main)
  | .holdCapacity => historyBitStepMove 9 2 (by decide) none .holdCapacity (.move .archiveDraw)
  | .archiveDraw => historyBitStepMove 0 8 (by decide) none .archiveDraw (.move .feedDraw)
  | .feedDraw => historyBitStepMove 8 9 (by decide) none .feedDraw (.width false HistoryBitStepWidth.main)
  | .writeDraw => historyBitStepMove 9 0 (by decide) none .writeDraw .stampCapacity
  | .writeCapacity => historyBitStepMove 2 0 (by decide) none .writeCapacity (.move .restoreHeader)
  | .restoreHeader => historyBitStepMove 7 0 (by decide) none .restoreHeader (.evaluate HistoryBitStepEvaluate.main)

private def historyBitStepProgram : HistoryBitStepLabel → HistoryBitStepCode
  | .move part => (historyBitStepTransfer part).code
  | .stampDraw => push 0 (fun _ => some false) <|
      load (fun _ => historyBitStepInitial) (goto fun _ => .move .writeDraw)
  | .stampCapacity => push 0 (fun _ => some false) <|
      load (fun _ => historyBitStepInitial) (goto fun _ => .move .writeCapacity)
  | .width field label => StackIndexEmbedding.statement historyBitStepWidthSlots
      ((historyBitStepWidthTag field).returningStatement (historyBitStepWidthAfter field) (HistoryBitStepWidth.m label))
  | .evaluate label => StackIndexEmbedding.statement historyBitStepEvaluateSlots
      (historyBitStepEvaluateTag.returningStatement .finish (HistoryBitStepEvaluate.m label))
  | .finish => load (fun _ => historyBitStepInitial) halt

/-- The two live binary words feed the same significant-width routine,
then the supplied unary header and both widths feed the history step. -/
abbrev steinerUnaryForestHistoryBitStepMachine : FinTM2 where
  K := Fin 10
  k₀ := 0
  k₁ := 6
  Γ _ := HistoryBitStepSymbol
  Λ := HistoryBitStepLabel
  σ := HistoryBitStepRegister
  m := historyBitStepProgram
  main := .move .header
  initialState := historyBitStepInitial

private def historyBitStepTapes (input capacity header archive active : List HistoryBitStepSymbol) :
    Fin 10 → List HistoryBitStepSymbol :=
  ![input,[],capacity,[],[],[],[],header,archive,active]

private def historyBitStepCfg (label : Option HistoryBitStepLabel) (tapes : Fin 10 → List HistoryBitStepSymbol) :
    steinerUnaryForestHistoryBitStepMachine.Cfg := ⟨label,historyBitStepInitial,tapes⟩

private abbrev HistoryBitStepRun (a b : steinerUnaryForestHistoryBitStepMachine.Cfg) (clock : ℕ) :=
  EvalsToInTime steinerUnaryForestHistoryBitStepMachine.step a (some b) clock
private def historyBitStepOne {a b : steinerUnaryForestHistoryBitStepMachine.Cfg}
    (move : steinerUnaryForestHistoryBitStepMachine.step a = some b) : HistoryBitStepRun a b 1 :=
  ⟨⟨1,move⟩,le_rfl⟩
private def historyBitStepThen {a b c : steinerUnaryForestHistoryBitStepMachine.Cfg} {x y : ℕ}
    (first : HistoryBitStepRun a b x) (second : HistoryBitStepRun b c y) : HistoryBitStepRun a c (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ first second

private def historyBitStepSplit (part : StackPrefixMove (Fin 10) HistoryBitStepSymbol HistoryBitStepLabel HistoryBitStepRegister)
    (on : historyBitStepProgram part.again = part.code) (word suffix : List HistoryBitStepSymbol)
    (before after : Fin 10 → List HistoryBitStepSymbol)
    (shape : before part.source = word++none::suffix) (clean : none ∉ word)
    (marker : part.delimiter = some none) (turned : part.afterTapes word (none::suffix) before = after)
    (reg : part.initial = historyBitStepInitial) :
    HistoryBitStepRun (historyBitStepCfg (some part.again) before) (historyBitStepCfg part.after after) (word.length+1) := by
  have allowed (value : HistoryBitStepSymbol) (member : value ∈ word) : part.accept (some value) = true := by
    have notMarker : value ≠ none := fun equal => clean (equal ▸ member)
    simp only [StackPrefixMove.accept,marker,ne_eq,Option.some.injEq,decide_eq_true_eq]
    exact notMarker
  have stop : part.accept (none::suffix).head? = false := by simp [StackPrefixMove.accept,marker]
  have run := part.run (host := historyBitStepProgram) on word (none::suffix) before shape allowed stop
  rw [turned,reg] at run
  exact run

private def historyBitStepMoveAll (part : StackPrefixMove (Fin 10) HistoryBitStepSymbol HistoryBitStepLabel HistoryBitStepRegister)
    (on : historyBitStepProgram part.again = part.code) (word : List HistoryBitStepSymbol)
    (before after : Fin 10 → List HistoryBitStepSymbol)
    (shape : before part.source = word) (marker : part.delimiter = none)
    (turned : part.afterTapes word [] before = after) (reg : part.initial = historyBitStepInitial) :
    HistoryBitStepRun (historyBitStepCfg (some part.again) before) (historyBitStepCfg part.after after) (word.length+1) := by
  have run := part.runAll (host := historyBitStepProgram) on word before shape marker
  rw [turned,reg] at run
  exact run

private theorem historyBitStepClean (word : List Bool) : none ∉ word.map some := by
  simp

private def historyBitStepWidthWord (word : List Bool) : List HistoryBitStepSymbol :=
  (steinerBinarySignificantWidthAnswer word).map some

private noncomputable def historyBitStepWidthRun (field : Bool) (word : List Bool)
    (input held header : List HistoryBitStepSymbol) :
    HistoryBitStepRun
      (historyBitStepCfg (some (.width field HistoryBitStepWidth.main)) (historyBitStepTapes input held header [] (word.map some)))
      (historyBitStepCfg (some (historyBitStepWidthAfter field)) (historyBitStepTapes input held header [] (historyBitStepWidthWord word)))
      (2*word.length+2) := by
  let extra := historyBitStepTapes input held header [] []
  let tag := historyBitStepWidthTag field
  let next := historyBitStepWidthAfter field
  let out := steinerBinarySignificantWidthAnswer word
  have spare (slot : Fin 2) : extra (historyBitStepWidthSlots slot) = [] := by
    fin_cases slot <;> rfl
  have first := StackIndexEmbedding.mountedReturn_mappedSingleton historyBitStepWidthSlots tag next
    extra spare (initList HistoryBitStepWidth word) 0 word (.width field HistoryBitStepWidth.main)
    historyBitStepInitial rfl rfl (fun _ => rfl)
  have last := StackIndexEmbedding.mountedReturn_mappedSingleton historyBitStepWidthSlots tag next
    extra spare (haltList HistoryBitStepWidth out) 0 out next historyBitStepInitial rfl rfl (fun _ => rfl)
  have run := StackIndexEmbedding.mountedReturn_run historyBitStepWidthSlots tag next extra
    (base := HistoryBitStepWidth.m) (host := historyBitStepProgram) (fun _ => rfl)
    (steinerBinarySignificantWidthMachine_run word)
  rw [first,last] at run
  have fill (data : List HistoryBitStepSymbol) :
      Function.update extra (historyBitStepWidthSlots (0 : Fin 2)) data = historyBitStepTapes input held header [] data := by
    funext slot
    fin_cases slot <;> rfl
  rw [fill,fill] at run
  exact run

private def historyBitStepOpen (input : SteinerForestHistoryBitInput) :
    let header := historyBitStepHeader input
    let capacity := input.capacity.map some
    let draw := input.draw.map some
    HistoryBitStepRun
      (historyBitStepCfg (some (.move .header)) (historyBitStepTapes (encodeSteinerUnaryForestHistoryBitStep input) [] [] [] []))
      (historyBitStepCfg (some (.width true HistoryBitStepWidth.main)) (historyBitStepTapes draw [] header.reverse [] capacity))
      (header.length+2*input.capacity.length+3) := by
  let header := historyBitStepHeader input
  let capacity := input.capacity.map some
  let draw := input.draw.map some
  let before := historyBitStepTapes (header++none::(capacity++none::draw)) [] [] [] []
  let opened := historyBitStepTapes (capacity++none::draw) [] header.reverse [] []
  let archived := historyBitStepTapes draw [] header.reverse capacity.reverse []
  let active := historyBitStepTapes draw [] header.reverse [] capacity
  let readHeader := historyBitStepTransfer .header
  let readCapacity := historyBitStepTransfer .archiveCapacity
  let feedCapacity := historyBitStepTransfer .feedCapacity
  have clean : none ∉ header := historyBitStepClean _
  have afterHeader : readHeader.afterTapes header (none::(capacity++none::draw)) before = opened := by
    change Function.update (Function.update before (7 : Fin 10) ([]++header.reverse++before 7)) 0 (capacity++none::draw) = _
    have vacant : before 7 = [] := rfl
    rw [vacant,List.nil_append,List.append_nil]
    funext slot
    fin_cases slot <;> rfl
  have afterArchive : readCapacity.afterTapes capacity (none::draw) opened = archived := by
    change Function.update (Function.update opened (8 : Fin 10) ([]++capacity.reverse++opened 8)) 0 draw = _
    have vacant : opened 8 = [] := rfl
    rw [vacant,List.nil_append,List.append_nil]
    funext slot
    fin_cases slot <;> rfl
  have afterFeed : feedCapacity.afterTapes capacity.reverse [] archived = active := by
    change Function.update (Function.update archived (9 : Fin 10) ([]++capacity.reverse.reverse++archived 9)) 8 [] = _
    have vacant : archived 9 = [] := rfl
    rw [vacant,List.reverse_reverse,List.nil_append,List.append_nil]
    funext slot
    fin_cases slot <;> rfl
  have first := historyBitStepSplit readHeader rfl header (capacity++none::draw) before opened rfl clean rfl afterHeader rfl
  have second := historyBitStepSplit readCapacity rfl capacity draw opened archived rfl (historyBitStepClean _) rfl afterArchive rfl
  have third := historyBitStepMoveAll feedCapacity rfl capacity.reverse archived active rfl rfl afterFeed rfl
  have run := historyBitStepThen (historyBitStepThen first second) third
  refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
  change header.length+1+(capacity.length+1)+(capacity.reverse.length+1) ≤ header.length+2*input.capacity.length+3
  simp only [capacity,List.length_map,List.length_reverse]
  omega

private def historyBitStepDrawInput (input : SteinerForestHistoryBitInput) :
    let header := (historyBitStepHeader input).reverse
    let capacity := historyBitStepWidthWord input.capacity
    let draw := input.draw.map some
    HistoryBitStepRun
      (historyBitStepCfg (some (.move .holdCapacity)) (historyBitStepTapes draw [] header [] capacity))
      (historyBitStepCfg (some (.width false HistoryBitStepWidth.main)) (historyBitStepTapes [] capacity header [] draw))
      (capacity.length+2*input.draw.length+3) := by
  let header := (historyBitStepHeader input).reverse
  let capacity := historyBitStepWidthWord input.capacity
  let draw := input.draw.map some
  let before := historyBitStepTapes draw [] header [] capacity
  let held := historyBitStepTapes draw capacity header [] []
  let archived := historyBitStepTapes [] capacity header draw.reverse []
  let active := historyBitStepTapes [] capacity header [] draw
  let keepCapacity := historyBitStepTransfer .holdCapacity
  let readDraw := historyBitStepTransfer .archiveDraw
  let feedDraw := historyBitStepTransfer .feedDraw
  have afterHold : keepCapacity.afterTapes capacity [] before = held := by
    change Function.update (Function.update before (2 : Fin 10) ([]++capacity.reverse++before 2)) 9 [] = _
    have vacant : before 2 = [] := rfl
    have order : capacity.reverse = capacity := by
      simp only [capacity,historyBitStepWidthWord,steinerBinarySignificantWidthAnswer,List.map_replicate,List.reverse_replicate]
    rw [vacant,order,List.nil_append,List.append_nil]
    funext slot
    fin_cases slot <;> rfl
  have afterArchive : readDraw.afterTapes draw [] held = archived := by
    change Function.update (Function.update held (8 : Fin 10) ([]++draw.reverse++held 8)) 0 [] = _
    have vacant : held 8 = [] := rfl
    rw [vacant,List.nil_append,List.append_nil]
    funext slot
    fin_cases slot <;> rfl
  have afterFeed : feedDraw.afterTapes draw.reverse [] archived = active := by
    change Function.update (Function.update archived (9 : Fin 10) ([]++draw.reverse.reverse++archived 9)) 8 [] = _
    have vacant : archived 9 = [] := rfl
    rw [vacant,List.reverse_reverse,List.nil_append,List.append_nil]
    funext slot
    fin_cases slot <;> rfl
  have first := historyBitStepMoveAll keepCapacity rfl capacity before held rfl rfl afterHold rfl
  have second := historyBitStepMoveAll readDraw rfl draw held archived rfl rfl afterArchive rfl
  have third := historyBitStepMoveAll feedDraw rfl draw.reverse archived active rfl rfl afterFeed rfl
  have run := historyBitStepThen (historyBitStepThen first second) third
  refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
  change capacity.length+1+(draw.length+1)+(draw.reverse.length+1) ≤ capacity.length+2*input.draw.length+3
  simp only [draw,List.length_reverse,List.length_map]
  omega

private def historyBitStepPacked (input : SteinerForestHistoryBitInput) : List HistoryBitStepSymbol :=
  (encodeSteinerUnaryForestHistoryWidthStep input.widthInput).map some

private theorem historyBitStepPacked_parts (input : SteinerForestHistoryBitInput) :
    historyBitStepPacked input =
      historyBitStepHeader input++historyBitStepWidthWord input.capacity++some false::
        (historyBitStepWidthWord input.draw++[some false]) := by
  simp only [historyBitStepPacked,encodeSteinerUnaryForestHistoryWidthStep,SteinerForestHistoryBitInput.widthInput,
    historyBitStepHeader,historyBitStepWidthWord,steinerBinarySignificantWidthAnswer,encodeSteinerUnaryFactorProduct,
    List.flatMap_cons,List.flatMap_nil,List.append_assoc,List.map_append,List.map_cons,List.map_nil,List.cons_append,
    List.append_nil]
  rfl

private def historyBitStepPack (input : SteinerForestHistoryBitInput) :
    let header := historyBitStepHeader input
    let capacity := historyBitStepWidthWord input.capacity
    let draw := historyBitStepWidthWord input.draw
    HistoryBitStepRun
      (historyBitStepCfg (some .stampDraw) (historyBitStepTapes [] capacity header.reverse [] draw))
      (historyBitStepCfg (some (.evaluate HistoryBitStepEvaluate.main)) (historyBitStepTapes (historyBitStepPacked input) [] [] [] []))
      (header.length+capacity.length+draw.length+5) := by
  let header := historyBitStepHeader input
  let capacity := historyBitStepWidthWord input.capacity
  let draw := historyBitStepWidthWord input.draw
  let before := historyBitStepTapes [] capacity header.reverse [] draw
  let drawMarked := historyBitStepTapes [some false] capacity header.reverse [] draw
  let drawPacked := historyBitStepTapes (draw++[some false]) capacity header.reverse [] []
  let capMarked := historyBitStepTapes (some false::(draw++[some false])) capacity header.reverse [] []
  let capPacked := historyBitStepTapes (capacity++some false::(draw++[some false])) [] header.reverse [] []
  let ready := historyBitStepTapes (historyBitStepPacked input) [] [] [] []
  let writeDraw := historyBitStepTransfer .writeDraw
  let writeCapacity := historyBitStepTransfer .writeCapacity
  let restoreHeader := historyBitStepTransfer .restoreHeader
  have stampDraw : HistoryBitStepRun (historyBitStepCfg (some .stampDraw) before)
      (historyBitStepCfg (some (.move .writeDraw)) drawMarked) 1 := by
    apply historyBitStepOne
    change some (TM2.stepAux (historyBitStepProgram .stampDraw) historyBitStepInitial before) = _
    apply congrArg some
    apply congrArg (TM2.Cfg.mk (some (HistoryBitStepLabel.move .writeDraw)) historyBitStepInitial)
    funext slot
    fin_cases slot <;> rfl
  have stampCapacity : HistoryBitStepRun (historyBitStepCfg (some .stampCapacity) drawPacked)
      (historyBitStepCfg (some (.move .writeCapacity)) capMarked) 1 := by
    apply historyBitStepOne
    change some (TM2.stepAux (historyBitStepProgram .stampCapacity) historyBitStepInitial drawPacked) = _
    apply congrArg some
    apply congrArg (TM2.Cfg.mk (some (HistoryBitStepLabel.move .writeCapacity)) historyBitStepInitial)
    funext slot
    fin_cases slot <;> rfl
  have afterDraw : writeDraw.afterTapes draw [] drawMarked = drawPacked := by
    change Function.update (Function.update drawMarked (0 : Fin 10) ([]++draw.reverse++drawMarked 0)) 9 [] = _
    have marker : drawMarked 0 = [some false] := rfl
    have order : draw.reverse = draw := by
      simp only [draw,historyBitStepWidthWord,steinerBinarySignificantWidthAnswer,List.map_replicate,List.reverse_replicate]
    rw [marker,order,List.nil_append]
    funext slot
    fin_cases slot <;> rfl
  have afterCap : writeCapacity.afterTapes capacity [] capMarked = capPacked := by
    change Function.update (Function.update capMarked (0 : Fin 10) ([]++capacity.reverse++capMarked 0)) 2 [] = _
    have marker : capMarked 0 = some false::(draw++[some false]) := rfl
    have order : capacity.reverse = capacity := by
      simp only [capacity,historyBitStepWidthWord,steinerBinarySignificantWidthAnswer,List.map_replicate,List.reverse_replicate]
    rw [marker,order,List.nil_append]
    funext slot
    fin_cases slot <;> rfl
  have afterHeader : restoreHeader.afterTapes header.reverse [] capPacked = ready := by
    change Function.update (Function.update capPacked (0 : Fin 10) ([]++header.reverse.reverse++capPacked 0)) 7 [] = _
    have rest : capPacked 0 = capacity++some false::(draw++[some false]) := rfl
    rw [rest,List.reverse_reverse,List.nil_append]
    have framed : header++(capacity++some false::(draw++[some false])) = historyBitStepPacked input := by
      rw [historyBitStepPacked_parts,List.append_assoc]
    rw [framed]
    funext slot
    fin_cases slot <;> rfl
  have first := historyBitStepMoveAll writeDraw rfl draw drawMarked drawPacked rfl rfl afterDraw rfl
  have second := historyBitStepMoveAll writeCapacity rfl capacity capMarked capPacked rfl rfl afterCap rfl
  have third := historyBitStepMoveAll restoreHeader rfl header.reverse capPacked ready rfl rfl afterHeader rfl
  have run := historyBitStepThen (historyBitStepThen (historyBitStepThen (historyBitStepThen stampDraw first) stampCapacity) second) third
  refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
  change 1+(draw.length+1)+1+(capacity.length+1)+(header.reverse.length+1) ≤ header.length+capacity.length+draw.length+5
  rw [List.length_reverse]
  omega

private def historyBitStepResultTapes (word : List HistoryBitStepSymbol) : Fin 10 → List HistoryBitStepSymbol :=
  Function.update (fun _ => []) 6 word

private noncomputable def historyBitStepEvaluateRun (input : SteinerForestHistoryBitInput) :
    let packed := historyBitStepPacked input
    let out := steinerUnaryForestHistoryBitStepAnswer input
    HistoryBitStepRun
      (historyBitStepCfg (some (.evaluate HistoryBitStepEvaluate.main)) (historyBitStepTapes packed [] [] [] []))
      (historyBitStepCfg (some .finish) (historyBitStepResultTapes out)) (3*packed.length+6) := by
  let packed := encodeSteinerUnaryForestHistoryWidthStep input.widthInput
  let out := steinerUnaryForestHistoryWidthStepAnswer input.widthInput
  let extra : Fin 10 → List HistoryBitStepSymbol := fun _ => []
  have spare (slot : Fin 7) : extra (historyBitStepEvaluateSlots slot) = [] := rfl
  have first := StackIndexEmbedding.mountedReturn_mappedSingleton historyBitStepEvaluateSlots historyBitStepEvaluateTag .finish
    extra spare (initList HistoryBitStepEvaluate packed) 0 packed (.evaluate HistoryBitStepEvaluate.main)
    historyBitStepInitial rfl rfl (fun _ => rfl)
  have last := StackIndexEmbedding.mountedReturn_mappedSingleton historyBitStepEvaluateSlots historyBitStepEvaluateTag .finish
    extra spare (haltList HistoryBitStepEvaluate out) 6 out .finish historyBitStepInitial rfl rfl (fun _ => rfl)
  have run := StackIndexEmbedding.mountedReturn_run historyBitStepEvaluateSlots historyBitStepEvaluateTag .finish extra
    (base := HistoryBitStepEvaluate.m) (host := historyBitStepProgram) (fun _ => rfl)
    (steinerUnaryForestHistoryWidthStepMachine_run input.widthInput)
  rw [first,last] at run
  have fill : Function.update extra (historyBitStepEvaluateSlots (0 : Fin 7)) (packed.map some) =
      historyBitStepTapes (historyBitStepPacked input) [] [] [] [] := by
    funext slot
    fin_cases slot <;> rfl
  change HistoryBitStepRun
    (historyBitStepCfg (some (.evaluate HistoryBitStepEvaluate.main))
      (Function.update extra (historyBitStepEvaluateSlots (0 : Fin 7)) (packed.map some)))
    (historyBitStepCfg (some .finish) (historyBitStepResultTapes (out.map some))) (3*packed.length+6) at run
  rw [fill] at run
  simpa only [historyBitStepPacked,steinerUnaryForestHistoryBitStepAnswer,packed,out,List.length_map] using run

private def historyBitStepFinish (word : List HistoryBitStepSymbol) :
    HistoryBitStepRun (historyBitStepCfg (some .finish) (historyBitStepResultTapes word))
      (haltList steinerUnaryForestHistoryBitStepMachine word) 1 := by
  apply historyBitStepOne
  change some (historyBitStepCfg none (historyBitStepResultTapes word)) = _
  apply congrArg some
  apply congrArg (TM2.Cfg.mk none historyBitStepInitial)
  funext slot
  fin_cases slot <;> rfl

private theorem historyBitStepPackedLength (input : SteinerForestHistoryBitInput) :
    (historyBitStepPacked input).length =
      (historyBitStepHeader input).length+(historyBitStepWidthWord input.capacity).length+
        (historyBitStepWidthWord input.draw).length+2 := by
  rw [historyBitStepPacked_parts]
  simp only [List.length_append,List.length_cons,List.length_nil]
  omega

private theorem historyBitStepRawLength (input : SteinerForestHistoryBitInput) :
    (encodeSteinerUnaryForestHistoryBitStep input).length =
      (historyBitStepHeader input).length+input.capacity.length+input.draw.length+2 := by
  simp only [encodeSteinerUnaryForestHistoryBitStep,List.length_append,List.length_cons,List.length_map]
  omega

private theorem historyBitStepWidthWord_length_le (word : List Bool) :
    (historyBitStepWidthWord word).length ≤ word.length := by
  simpa only [historyBitStepWidthWord,List.length_map] using steinerBinarySignificantWidthAnswer_length_le word

/-- The result is at most as long as the original packet. -/
theorem steinerUnaryForestHistoryBitStepAnswer_length_le (input : SteinerForestHistoryBitInput) :
    (steinerUnaryForestHistoryBitStepAnswer input).length ≤ (encodeSteinerUnaryForestHistoryBitStep input).length := by
  have answer : (steinerUnaryForestHistoryBitStepAnswer input).length ≤ (historyBitStepPacked input).length := by
    simpa only [steinerUnaryForestHistoryBitStepAnswer,historyBitStepPacked,List.length_map] using
      steinerUnaryForestHistoryWidthStepAnswer_length_le input.widthInput
  apply answer.trans
  rw [historyBitStepPackedLength,historyBitStepRawLength]
  have cap := historyBitStepWidthWord_length_le input.capacity
  have draw := historyBitStepWidthWord_length_le input.draw
  omega

/-- Both significant lengths and the dyadic decision are computed natively from the supplied words. -/
noncomputable def steinerUnaryForestHistoryBitStepMachine_run (input : SteinerForestHistoryBitInput) :
    let raw := encodeSteinerUnaryForestHistoryBitStep input
    TM2OutputsInTime steinerUnaryForestHistoryBitStepMachine raw (some (steinerUnaryForestHistoryBitStepAnswer input))
      (9*raw.length+10) := by
  let raw := encodeSteinerUnaryForestHistoryBitStep input
  let word := steinerUnaryForestHistoryBitStepAnswer input
  let header := historyBitStepHeader input
  let capacity := historyBitStepWidthWord input.capacity
  let draw := historyBitStepWidthWord input.draw
  have opened := historyBitStepOpen input
  have first := historyBitStepWidthRun true input.capacity (input.draw.map some) [] header.reverse
  have prepared := historyBitStepDrawInput input
  have second := historyBitStepWidthRun false input.draw [] capacity header.reverse
  have packed := historyBitStepPack input
  have evaluate := historyBitStepEvaluateRun input
  have run := historyBitStepThen (historyBitStepThen (historyBitStepThen (historyBitStepThen (historyBitStepThen
    (historyBitStepThen opened first) prepared) second) packed) evaluate) (historyBitStepFinish word)
  have initial : initList steinerUnaryForestHistoryBitStepMachine raw =
      historyBitStepCfg (some (.move .header)) (historyBitStepTapes raw [] [] [] []) := by
    apply congrArg (TM2.Cfg.mk (some (HistoryBitStepLabel.move .header)) historyBitStepInitial)
    funext slot
    fin_cases slot <;> rfl
  change EvalsToInTime _ (initList steinerUnaryForestHistoryBitStepMachine raw) (some (haltList _ word)) _
  rw [initial]
  refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
  change header.length+2*input.capacity.length+3+(2*input.capacity.length+2)+
    (capacity.length+2*input.draw.length+3)+(2*input.draw.length+2)+
    (header.length+capacity.length+draw.length+5)+(3*(historyBitStepPacked input).length+6)+1 ≤
      9*raw.length+10
  rw [historyBitStepPackedLength,show raw.length = header.length+input.capacity.length+input.draw.length+2 from
    historyBitStepRawLength input]
  have cap : capacity.length ≤ input.capacity.length := historyBitStepWidthWord_length_le input.capacity
  have coin : draw.length ≤ input.draw.length := historyBitStepWidthWord_length_le input.draw
  change header.length+2*input.capacity.length+3+(2*input.capacity.length+2)+
    (capacity.length+2*input.draw.length+3)+(2*input.draw.length+2)+
    (header.length+capacity.length+draw.length+5)+(3*(header.length+capacity.length+draw.length+2)+6)+1 ≤ _
  omega

noncomputable def steinerUnaryForestHistoryBitStepMachine_polytime :
    TM2ComputableInPolyTime encodeSteinerUnaryForestHistoryBitStep id steinerUnaryForestHistoryBitStepAnswer where
  tm := steinerUnaryForestHistoryBitStepMachine
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time := Polynomial.C 9*Polynomial.X+Polynomial.C 10
  outputsFun input := by
    simpa only [Equiv.refl,id_eq,List.map_id_fun,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X]
      using steinerUnaryForestHistoryBitStepMachine_run input

/-- At a nonroot node the emitted bit is the original cutoff test, and the
following tallies carry the original ancestor minimum in width form. -/
theorem steinerUnaryForestHistoryBitStepAnswer_cutoff {V : Type*} [DecidableEq V] [Fintype V] {h : ℕ}
    (sampleTier tier : ℕ) (tierFits : tier ≤ sampleTier) (units : HeightNode V h → ℕ)
    (node : HeightNode V h) (nonroot : node ≠ heightRoot) (capacity draw : List Bool)
    (value : binaryWordValue capacity = units node) :
    let parent := steinerHistoryCapacityWidth tier units (heightParent node)
    steinerUnaryForestHistoryBitStepAnswer ⟨sampleTier,tier,parent,capacity,draw⟩ =
      (decide (binaryWordValue draw < historyCutoff sampleTier tier units node)::
        List.replicate (steinerHistoryCapacityWidth tier units node) true).map some := by
  let parent := steinerHistoryCapacityWidth tier units (heightParent node)
  let result := steinerForestHistoryWidthStep sampleTier tier parent (units node).size (binaryWordValue draw).size
  obtain ⟨width,verdict⟩ := steinerForestHistoryWidthStep_spec sampleTier tier tierFits units node nonroot (binaryWordValue draw)
  change result.1 = _ at width
  change (result.2 = true ↔ _) at verdict
  have decision : result.2 = decide (binaryWordValue draw < historyCutoff sampleTier tier units node) := by
    apply Bool.eq_iff_iff.mpr
    simpa only [decide_eq_true_eq] using verdict
  unfold steinerUnaryForestHistoryBitStepAnswer steinerUnaryForestHistoryWidthStepAnswer SteinerForestHistoryBitInput.widthInput
  dsimp only
  rw [value]
  change (result.2::List.replicate result.1 true).map some = _
  rw [width,decision]

end OnlineReachabilityPreservers
