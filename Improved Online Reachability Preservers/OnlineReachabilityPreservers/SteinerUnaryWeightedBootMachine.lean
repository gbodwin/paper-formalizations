import OnlineReachabilityPreservers.SteinerUnaryWeightedPriceWordsMachine
import OnlineReachabilityPreservers.SteinerStackMountedReturn

/-! Build a native initial table and exact scale, word and fuel from the same price table. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

/-- Keep the control fields and initialized table in distinct parts of the same frame. -/
abbrev SteinerWeightedBootSymbol := Unit ⊕ (SteinerAlignmentSymbol ⊕ Option Bool)
private abbrev BootSymbol := SteinerWeightedBootSymbol
private def bootPriceSymbol (symbol : SteinerAlignmentSymbol) : BootSymbol := Sum.inr (Sum.inl symbol)
private def bootControlSymbol (symbol : Option Bool) : BootSymbol := Sum.inr (Sum.inr symbol)
private def bootBoundary : BootSymbol := Sum.inl ()
private def bootPriceBoundary : BootSymbol := bootPriceSymbol (Sum.inr (false,false))
private def bootControlTally : BootSymbol := bootControlSymbol (some true)
private def bootPriceTally : BootSymbol := bootPriceSymbol (Sum.inl (some true))

/-- Supply the ordered optional unary key prices. -/
def encodeSteinerUnaryWeightedBoot {n : ℕ} (prices : List ((Fin n × Fin n) × Option ℕ)) : List SteinerWeightedBootSymbol :=
  (encodeSteinerUnaryWeightedPrices prices).map bootPriceSymbol

/-- Return the reference control fields followed by the exact stable zero-charge table. -/
def steinerUnaryWeightedBootAnswer {n : ℕ} (prices : List ((Fin n × Fin n) × Option ℕ)) : List SteinerWeightedBootSymbol :=
  (steinerUnaryWeightedControlsAnswer (steinerWeightedPriceTotal prices)).map bootControlSymbol++bootBoundary::
    (encodeSteinerUnaryWeightedStateTable (steinerWeightedInitialRowsFromPrices prices)).map bootPriceSymbol

private abbrev BootPrice := steinerUnaryWeightedPriceWordsMachine
private abbrev BootInit := steinerUnaryWeightedInitialTableMachine
private abbrev BootControls := steinerUnaryWeightedControlsMachine
private instance : Fintype BootPrice.Λ := BootPrice.ΛFin
private instance : Fintype BootPrice.σ := BootPrice.σFin
private instance : Fintype BootInit.Λ := BootInit.ΛFin
private instance : Fintype BootInit.σ := BootInit.σFin
private instance : Fintype BootControls.Λ := BootControls.ΛFin
private instance : Fintype BootControls.σ := BootControls.σFin

private inductive BootMove where
  | feedCosts | parkTable | emitTable | parkControls | emitControls
  deriving DecidableEq

private instance : Fintype BootMove where
  elems := {.feedCosts,.parkTable,.emitTable,.parkControls,.emitControls}
  complete := by intro part; cases part <;> simp

private inductive BootLabel where
  | splitPrices
  | feedTotal
  | move (part : BootMove)
  | price (label : BootPrice.Λ)
  | row (label : BootInit.Λ)
  | control (label : BootControls.Λ)
  deriving Fintype

private inductive BootPort where
  | rows | table | input | prices | total | controls | scratch | stored | answer
  deriving DecidableEq

private def bootSlot : BootPort → Fin 15
  | .rows => 0
  | .table => 1
  | .input => 4
  | .prices => 5
  | .total => 7
  | .controls => 8
  | .scratch => 12
  | .stored => 13
  | .answer => 14

private abbrev BootRegister := Option BootSymbol × BootPrice.σ × BootInit.σ × BootControls.σ
private abbrev BootCode := StackMachineTag.Program (Fin 15) BootSymbol BootLabel BootRegister

private def bootInitial : BootRegister := (none,BootPrice.initialState,BootInit.initialState,BootControls.initialState)
private def bootGoto (label : BootLabel) : BootCode := load (fun _ => bootInitial) (goto fun _ => label)
private def bootHalt : BootCode := load (fun _ => bootInitial) halt
private def bootPop (port : BootPort) (rest : BootCode) : BootCode :=
  pop (bootSlot port) (fun _ seen => (seen,BootPrice.initialState,BootInit.initialState,BootControls.initialState)) rest
private def bootKeep (port : BootPort) (rest : BootCode) : BootCode :=
  push (bootSlot port) (fun r => r.1.getD bootBoundary) rest
private def bootStamp (port : BootPort) (symbol : BootSymbol) (rest : BootCode) : BootCode :=
  push (bootSlot port) (fun _ => symbol) rest

private def bootReadPrice : BootSymbol → Option SteinerAlignmentSymbol
  | Sum.inr (Sum.inl symbol) => some symbol
  | _ => none

private def bootReadControl : BootSymbol → Option (Option Bool)
  | Sum.inr (Sum.inr symbol) => some symbol
  | _ => none

private def bootPriceTag : StackMachineTag SteinerAlignmentSymbol BootSymbol BootPrice.Λ BootLabel BootPrice.σ BootRegister where
  writeSymbol := bootPriceSymbol
  readSymbol := bootReadPrice
  writeRegister r := (none,r,BootInit.initialState,BootControls.initialState)
  readRegister r := r.2.1
  writeLabel := .price
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def bootInitTag : StackMachineTag SteinerAlignmentSymbol BootSymbol BootInit.Λ BootLabel BootInit.σ BootRegister where
  writeSymbol := bootPriceSymbol
  readSymbol := bootReadPrice
  writeRegister r := (none,BootPrice.initialState,r,BootControls.initialState)
  readRegister r := r.2.2.1
  writeLabel := .row
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def bootControlsTag : StackMachineTag (Option Bool) BootSymbol BootControls.Λ BootLabel BootControls.σ BootRegister where
  writeSymbol := bootControlSymbol
  readSymbol := bootReadControl
  writeRegister r := (none,BootPrice.initialState,BootInit.initialState,r)
  readRegister r := r.2.2.2
  writeLabel := .control
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def bootSlots (count : ℕ) (fits : count ≤ 15) : Fin count ↪ Fin 15 where
  toFun i := i.castLE fits
  inj' := fun _ _ equal => Fin.ext (congrArg (Fin.val : Fin 15 → ℕ) equal)

private abbrev bootPriceSlots := bootSlots 8 (by decide)
private abbrev bootInitSlots := bootSlots 5 (by decide)
private abbrev bootControlsSlots := bootSlots 12 (by decide)

private def bootPriceStart : BootLabel := .price BootPrice.main
private def bootInitStart : BootLabel := .row BootInit.main
private def bootControlsStart : BootLabel := .control BootControls.main

private def bootSource : BootMove → BootPort
  | .feedCosts | .emitControls => .scratch
  | .parkTable => .table
  | .emitTable => .stored
  | .parkControls => .controls

private def bootDestination : BootMove → BootPort
  | .feedCosts => .rows
  | .parkTable => .stored
  | .emitTable | .emitControls => .answer
  | .parkControls => .scratch

private def bootAfter : BootMove → Option BootLabel
  | .feedCosts => some bootInitStart
  | .parkTable => some bootControlsStart
  | .emitTable => some (.move .parkControls)
  | .parkControls => some (.move .emitControls)
  | .emitControls => none

private def bootEndMove : BootMove → BootCode
  | .emitTable => bootStamp .answer bootBoundary (bootGoto (.move .parkControls))
  | part => (bootAfter part).elim bootHalt bootGoto

private def bootIsPriceBoundary : Option BootSymbol → Bool
  | some (.inr (.inl (.inr (false,false)))) => true
  | _ => false

private def bootProgram : BootLabel → BootCode
  | .splitPrices => bootPop .prices <|
    branch (fun r => r.1.isSome)
      (branch (fun r => bootIsPriceBoundary r.1) (bootGoto .feedTotal) (bootKeep .scratch (bootGoto .splitPrices)))
      bootHalt
  | .feedTotal => bootPop .prices <|
    branch (fun r => r.1.isSome)
      (bootStamp .total bootControlTally (bootGoto .feedTotal)) (bootGoto (.move .feedCosts))
  | .move part => bootPop (bootSource part) <|
    branch (fun r => r.1.isSome) (bootKeep (bootDestination part) (bootGoto (.move part))) (bootEndMove part)
  | .price label => StackIndexEmbedding.statement bootPriceSlots
    (bootPriceTag.returningStatement .splitPrices (BootPrice.m label))
  | .row label => StackIndexEmbedding.statement bootInitSlots
    (bootInitTag.returningStatement (.move .parkTable) (BootInit.m label))
  | .control label => StackIndexEmbedding.statement bootControlsSlots
    (bootControlsTag.returningStatement (.move .emitTable) (BootControls.m label))

/-- Run conversion, table initialization and control generation in one native machine. -/
abbrev steinerUnaryWeightedBootMachine : FinTM2 where
  K := Fin 15
  k₀ := 4
  k₁ := 14
  Γ _ := BootSymbol
  Λ := BootLabel
  main := bootPriceStart
  σ := BootRegister
  initialState := bootInitial
  m := bootProgram

@[ext]
private structure BootTapes where
  rows : List BootSymbol := []
  table : List BootSymbol := []
  input : List BootSymbol := []
  prices : List BootSymbol := []
  total : List BootSymbol := []
  controls : List BootSymbol := []
  scratch : List BootSymbol := []
  stored : List BootSymbol := []
  answer : List BootSymbol := []

private def bootGet (tapes : BootTapes) : BootPort → List BootSymbol
  | .rows => tapes.rows
  | .table => tapes.table
  | .input => tapes.input
  | .prices => tapes.prices
  | .total => tapes.total
  | .controls => tapes.controls
  | .scratch => tapes.scratch
  | .stored => tapes.stored
  | .answer => tapes.answer

private def bootPut (tapes : BootTapes) (port : BootPort) (word : List BootSymbol) : BootTapes :=
  match port with
  | .rows => {tapes with rows := word}
  | .table => {tapes with table := word}
  | .input => {tapes with input := word}
  | .prices => {tapes with prices := word}
  | .total => {tapes with total := word}
  | .controls => {tapes with controls := word}
  | .scratch => {tapes with scratch := word}
  | .stored => {tapes with stored := word}
  | .answer => {tapes with answer := word}

private def bootStacks (tapes : BootTapes) : Fin 15 → List BootSymbol :=
  ![tapes.rows,tapes.table,[],[],tapes.input,tapes.prices,[],tapes.total,tapes.controls,[],[],[],tapes.scratch,tapes.stored,tapes.answer]

private def bootCfg (label : Option BootLabel) (tapes : BootTapes) : steinerUnaryWeightedBootMachine.Cfg :=
  ⟨label,bootInitial,bootStacks tapes⟩

private abbrev BootRun (a b : steinerUnaryWeightedBootMachine.Cfg) (time : ℕ) :=
  EvalsToInTime steinerUnaryWeightedBootMachine.step a (some b) time

private def bootOne {a b : steinerUnaryWeightedBootMachine.Cfg}
    (step : steinerUnaryWeightedBootMachine.step a = some b) : BootRun a b 1 := ⟨⟨1,step⟩,le_rfl⟩

private def bootThen {a b c : steinerUnaryWeightedBootMachine.Cfg} {x y : ℕ}
    (first : BootRun a b x) (next : BootRun b c y) : BootRun a c (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ first next

private def bootWithin {a b : steinerUnaryWeightedBootMachine.Cfg} {x y : ℕ}
    (run : BootRun a b x) (fits : x ≤ y) : BootRun a b y :=
  ⟨run.toEvalsTo,run.steps_le_m.trans fits⟩

private theorem bootRead (tapes : BootTapes) (port : BootPort) :
    bootStacks tapes (bootSlot port) = bootGet tapes port := by
  cases port <;> rfl

private theorem bootWrite (tapes : BootTapes) (port : BootPort) (word : List BootSymbol) :
    Function.update (bootStacks tapes) (bootSlot port) word = bootStacks (bootPut tapes port word) := by
  cases port <;> funext i <;> fin_cases i <;> rfl

private theorem bootGetPut (tapes : BootTapes) (port source : BootPort) (word : List BootSymbol) :
    bootGet (bootPut tapes port word) source = if source = port then word else bootGet tapes source := by
  cases port <;> cases source <;> rfl

private theorem bootPutPut (tapes : BootTapes) (port : BootPort) (a b : List BootSymbol) :
    bootPut (bootPut tapes port a) port b = bootPut tapes port b := by
  cases port <;> rfl

private theorem bootPutsCommute (tapes : BootTapes) (source target : BootPort) (apart : source ≠ target)
    (input output : List BootSymbol) :
    bootPut (bootPut tapes source input) target output = bootPut (bootPut tapes target output) source input := by
  cases source <;> cases target <;> first | rfl | exact (apart rfl).elim


private theorem bootMovesApart (part : BootMove) : bootSource part ≠ bootDestination part := by
  cases part <;> decide +revert

private def bootCloseMove (part : BootMove) (tapes : BootTapes) : BootTapes :=
  match part with
  | .emitTable => {tapes with answer := bootBoundary::tapes.answer}
  | _ => tapes

private theorem bootMoveOne (part : BootMove) (symbol : BootSymbol) (tail : List BootSymbol)
    (tapes : BootTapes) :
    steinerUnaryWeightedBootMachine.step (bootCfg (some (.move part)) (bootPut tapes (bootSource part) (symbol::tail))) =
      some (bootCfg (some (.move part))
        (bootPut (bootPut tapes (bootDestination part) (symbol::bootGet tapes (bootDestination part))) (bootSource part) tail)) := by
  change some (TM2.stepAux (bootProgram (.move part)) bootInitial
    (bootStacks (bootPut tapes (bootSource part) (symbol::tail)))) = _
  simp only [bootProgram,bootPop,bootKeep,TM2.stepAux,bootRead,bootWrite,bootGetPut,bootPutPut,ite_true,
    List.head?_cons,List.tail_cons,Option.isSome_some,Option.getD_some,Bool.cond_true]
  rw [ite_eq_right (Ne.symm (bootMovesApart part)),bootPutsCommute _ _ _ (bootMovesApart part)]
  rfl

private theorem bootMoveEnd (part : BootMove) (tapes : BootTapes) :
    steinerUnaryWeightedBootMachine.step (bootCfg (some (.move part)) (bootPut tapes (bootSource part) [])) =
      some (bootCfg (bootAfter part) (bootCloseMove part (bootPut tapes (bootSource part) []))) := by
  change some (TM2.stepAux (bootProgram (.move part)) bootInitial (bootStacks (bootPut tapes (bootSource part) []))) = _
  simp only [bootProgram,bootPop,TM2.stepAux,bootRead,bootWrite,bootGetPut,bootPutPut,ite_true,
    List.head?_nil,List.tail_nil,Option.isSome_none,Bool.cond_false]
  cases part <;> simp only [bootEndMove,bootStamp,bootRead,bootWrite,TM2.stepAux,bootGet,bootPut,bootSource] <;> rfl

private def bootMove (part : BootMove) (data : List BootSymbol) (tapes : BootTapes) :
    BootRun (bootCfg (some (.move part)) (bootPut tapes (bootSource part) data))
      (bootCfg (bootAfter part) (bootCloseMove part (bootPut
        (bootPut tapes (bootDestination part) (data.reverse++bootGet tapes (bootDestination part))) (bootSource part) [])))
      (data.length+1) := by
  induction data generalizing tapes with
  | nil =>
    have unchanged : bootPut tapes (bootDestination part) (bootGet tapes (bootDestination part)) = tapes := by cases part <;> rfl
    rw [List.reverse_nil,List.nil_append,unchanged]
    exact bootOne (bootMoveEnd part tapes)
  | cons symbol data ih =>
    let D := bootDestination part
    have first := bootOne (bootMoveOne part symbol data tapes)
    have rest := ih (bootPut tapes D (symbol::bootGet tapes D))
    have all := bootThen first rest
    simpa only [D,bootGetPut,bootPutPut,ite_true,List.reverse_cons,List.length_cons,Nat.add_comm,List.append_assoc,
      List.singleton_append] using all

private theorem bootBoundaryFalse (raw : SteinerAlignmentSymbol) (safe : raw ≠ Sum.inr (false,false)) :
    bootIsPriceBoundary (some (bootPriceSymbol raw)) = false := by
  cases raw with
  | inl word => rfl
  | inr pair =>
    obtain ⟨first,second⟩ := pair
    cases first <;> cases second <;> first | rfl | exact (safe rfl).elim

private theorem bootSplitOne (symbol : SteinerAlignmentSymbol) (tail scratch : List BootSymbol)
    (safe : symbol ≠ Sum.inr (false,false)) :
    steinerUnaryWeightedBootMachine.step
      (bootCfg (some .splitPrices) {prices := bootPriceSymbol symbol::tail,scratch := scratch}) =
      some (bootCfg (some .splitPrices) {prices := tail,scratch := bootPriceSymbol symbol::scratch}) := by
  have no := bootBoundaryFalse symbol safe
  change some (TM2.stepAux (bootProgram .splitPrices) bootInitial
    (bootStacks {prices := bootPriceSymbol symbol::tail,scratch := scratch})) = _
  simp only [bootProgram,bootPop,bootKeep,TM2.stepAux,bootRead,bootWrite,bootPut,bootGet,
    List.head?_cons,List.tail_cons,Option.isSome_some,Option.getD_some,Bool.cond_true,no,Bool.cond_false]
  rfl

private theorem bootSplitEnd (tail scratch : List BootSymbol) :
    steinerUnaryWeightedBootMachine.step
      (bootCfg (some .splitPrices) {prices := bootPriceBoundary::tail,scratch := scratch}) =
      some (bootCfg (some .feedTotal) {prices := tail,scratch := scratch}) := by
  change some (TM2.stepAux (bootProgram .splitPrices) bootInitial (bootStacks {prices := bootPriceBoundary::tail,scratch := scratch})) = _
  simp only [bootProgram,bootPop,TM2.stepAux,bootRead,bootWrite,bootPut,bootGet,
    List.head?_cons,List.tail_cons,Option.isSome_some,Bool.cond_true]
  rfl

private def bootSplit (costs : List SteinerAlignmentSymbol) (total scratch : List BootSymbol)
    (safe : Sum.inr (false,false) ∉ costs) :
    BootRun (bootCfg (some .splitPrices) {prices := costs.map bootPriceSymbol++bootPriceBoundary::total,scratch := scratch})
      (bootCfg (some .feedTotal) {prices := total,scratch := (costs.map bootPriceSymbol).reverse++scratch}) (costs.length+1) := by
  induction costs generalizing scratch with
  | nil => exact bootOne (bootSplitEnd total scratch)
  | cons symbol costs ih =>
    have other : symbol ≠ Sum.inr (false,false) := by
      intro same
      exact safe (same ▸ List.mem_cons_self)
    have first := bootOne (bootSplitOne symbol (costs.map bootPriceSymbol++bootPriceBoundary::total) scratch other)
    have next := ih (bootPriceSymbol symbol::scratch) (fun member => safe (List.mem_cons_of_mem _ member))
    simpa only [List.map_cons,List.cons_append,List.reverse_cons,List.append_assoc,List.singleton_append,List.nil_append,
      List.length_cons,Nat.add_left_comm,Nat.add_assoc] using bootThen first next

private theorem bootTotalOne (data total scratch : List BootSymbol) :
    steinerUnaryWeightedBootMachine.step
      (bootCfg (some .feedTotal) {prices := bootPriceTally::data,total := total,scratch := scratch}) =
      some (bootCfg (some .feedTotal) {prices := data,total := bootControlTally::total,scratch := scratch}) := by
  change some (TM2.stepAux (bootProgram .feedTotal) bootInitial (bootStacks {prices := bootPriceTally::data,total := total,scratch := scratch})) = _
  simp only [bootProgram,bootPop,bootStamp,TM2.stepAux,bootRead,bootWrite,bootPut,bootGet,
    List.head?_cons,List.tail_cons,Option.isSome_some,Bool.cond_true]
  rfl

private theorem bootTotalEnd (total scratch : List BootSymbol) :
    steinerUnaryWeightedBootMachine.step (bootCfg (some .feedTotal) {total := total,scratch := scratch}) =
      some (bootCfg (some (.move .feedCosts)) {total := total,scratch := scratch}) := by
  change some (TM2.stepAux (bootProgram .feedTotal) bootInitial (bootStacks {total := total,scratch := scratch})) = _
  simp only [bootProgram,bootPop,TM2.stepAux,bootRead,bootWrite,bootPut,bootGet,
    List.head?_nil,List.tail_nil,Option.isSome_none,Bool.cond_false]
  rfl

private def bootTotal (paid : ℕ) (total scratch : List BootSymbol) :
    BootRun (bootCfg (some .feedTotal) {prices := List.replicate paid bootPriceTally,total := total,scratch := scratch})
      (bootCfg (some (.move .feedCosts)) {total := List.replicate paid bootControlTally++total,scratch := scratch}) (paid+1) := by
  induction paid generalizing total with
  | zero => exact bootOne (bootTotalEnd total scratch)
  | succ paid ih =>
    have first := bootOne (bootTotalOne (List.replicate paid bootPriceTally) total scratch)
    have next := ih (bootControlTally::total)
    have run := bootThen first next
    have out : List.replicate paid bootControlTally++bootControlTally::total =
        List.replicate (paid+1) bootControlTally++total := by
      rw [← List.singleton_append,← List.append_assoc,List.replicate_add,List.replicate_one]
    rw [out] at run
    simpa only [List.replicate_succ,Nat.add_assoc,Nat.add_left_comm] using run

private theorem bootInit (word : List BootSymbol) :
    initList steinerUnaryWeightedBootMachine word = bootCfg (some bootPriceStart) {input := word} := by
  apply congrArg (fun stk : Fin 15 → List BootSymbol => (⟨some bootPriceStart,bootInitial,stk⟩ : steinerUnaryWeightedBootMachine.Cfg))
  funext i
  fin_cases i <;> rfl

private theorem bootDone (word : List BootSymbol) :
    haltList steinerUnaryWeightedBootMachine word = bootCfg none {answer := word} := by
  apply congrArg (fun stk : Fin 15 → List BootSymbol => (⟨none,bootInitial,stk⟩ : steinerUnaryWeightedBootMachine.Cfg))
  funext i
  fin_cases i <;> rfl

private theorem bootMount {k A L S : Type} (slot : k ↪ Fin 15)
    (tag : StackMachineTag A BootSymbol L BootLabel S BootRegister) (returnTo : BootLabel)
    (tapes : BootTapes) (passive : ∀ i, bootStacks tapes (slot i) = []) (port : k) (host : BootPort)
    (same : slot port = bootSlot host) (word : List A) (cfg : TM2.Cfg (fun _ : k => A) L S)
    (label : BootLabel) (atLabel : (tag.returningConfiguration returnTo cfg).l = some label)
    (atRegister : tag.writeRegister cfg.var = bootInitial) [DecidableEq k]
    (atTapes : ∀ i, cfg.stk i = if i = port then word else []) :
    StackIndexEmbedding.mountedReturn slot tag returnTo (bootStacks tapes) cfg =
      bootCfg (some label) (bootPut tapes host (word.map tag.writeSymbol)) := by
  rw [StackIndexEmbedding.mountedReturn_mappedSingleton slot tag returnTo _
    passive cfg port word label _ atLabel atRegister atTapes,same,bootWrite]
  rfl

private noncomputable def bootRunPrice {n : ℕ} (prices : List ((Fin n × Fin n) × Option ℕ)) :
    let X := (encodeSteinerUnaryWeightedBoot prices).length
    BootRun (bootCfg (some bootPriceStart) {input := encodeSteinerUnaryWeightedBoot prices})
      (bootCfg (some .splitPrices) {prices := (steinerUnaryWeightedPriceWordsAnswer prices).map bootPriceSymbol}) (8*X+3) := by
  let raw := encodeSteinerUnaryWeightedPrices prices
  let answer := steinerUnaryWeightedPriceWordsAnswer prices
  have passive : ∀ i : Fin 8, bootStacks {} (bootPriceSlots i) = [] := by
    intro i
    fin_cases i <;> rfl
  have first := bootMount bootPriceSlots bootPriceTag .splitPrices {}
    passive 4 .input rfl raw (initList BootPrice raw) bootPriceStart rfl rfl (fun _ => rfl)
  have last := bootMount bootPriceSlots bootPriceTag .splitPrices {}
    passive 5 .prices rfl answer (haltList BootPrice answer) .splitPrices rfl rfl (fun _ => rfl)
  have lifted := StackIndexEmbedding.mountedReturn_run bootPriceSlots bootPriceTag .splitPrices (bootStacks {})
    (base := BootPrice.m) (host := bootProgram) (fun _ => rfl) (steinerUnaryWeightedPriceWordsMachine_run prices)
  rw [first,last] at lifted
  simp only [bootPriceTag,bootPut,raw,answer] at lifted
  simp only [encodeSteinerUnaryWeightedBoot,List.length_map]
  exact lifted

private noncomputable def bootRunInit {n : ℕ} (prices : List ((Fin n × Fin n) × Option (List Bool)))
    (total : List BootSymbol) :
    let costs := encodeSteinerUnaryWeightedInitialCosts prices
    let answer := steinerUnaryWeightedInitialTableAnswer steinerWeightedFinVertexCode prices
    BootRun (bootCfg (some bootInitStart) {rows := costs.map bootPriceSymbol,total := total})
      (bootCfg (some (.move .parkTable)) {table := answer.map bootPriceSymbol,total := total}) (6*costs.length+2) := by
  let raw := encodeSteinerUnaryWeightedInitialCosts prices
  let answer := steinerUnaryWeightedInitialTableAnswer steinerWeightedFinVertexCode prices
  have passive : ∀ i : Fin 5, bootStacks {total := total} (bootInitSlots i) = [] := by
    intro i
    fin_cases i <;> rfl
  have first := bootMount bootInitSlots bootInitTag (.move .parkTable) {total := total}
    passive 0 .rows rfl raw (initList BootInit raw) bootInitStart rfl rfl (fun _ => rfl)
  have last := bootMount bootInitSlots bootInitTag (.move .parkTable) {total := total}
    passive 1 .table rfl answer (haltList BootInit answer) (.move .parkTable) rfl rfl (fun _ => rfl)
  have lifted := StackIndexEmbedding.mountedReturn_run bootInitSlots bootInitTag (.move .parkTable)
    (bootStacks {total := total}) (base := BootInit.m) (host := bootProgram) (fun _ => rfl)
    (steinerUnaryWeightedInitialTableMachine_run steinerWeightedFinVertexCode prices)
  rw [first,last] at lifted
  exact lifted

private noncomputable def bootRunControls (total : ℕ) (stored : List BootSymbol) :
    BootRun (bootCfg (some bootControlsStart) {total := List.replicate total bootControlTally,stored := stored})
      (bootCfg (some (.move .emitTable)) {controls := (steinerUnaryWeightedControlsAnswer total).map bootControlSymbol,stored := stored})
      (steinerUnaryWeightedControlsTime total) := by
  let input := encodeSteinerUnaryWeightedControls total
  let answer := steinerUnaryWeightedControlsAnswer total
  have passive : ∀ i : Fin 12, bootStacks {stored := stored} (bootControlsSlots i) = [] := by
    intro i
    fin_cases i <;> rfl
  have first := bootMount bootControlsSlots bootControlsTag (.move .emitTable) {stored := stored}
    passive 7 .total rfl input (initList BootControls input) bootControlsStart rfl rfl (fun _ => rfl)
  have last := bootMount bootControlsSlots bootControlsTag (.move .emitTable) {stored := stored}
    passive 8 .controls rfl answer (haltList BootControls answer) (.move .emitTable) rfl rfl (fun _ => rfl)
  have lifted := StackIndexEmbedding.mountedReturn_run bootControlsSlots bootControlsTag (.move .emitTable)
    (bootStacks {stored := stored}) (base := BootControls.m) (host := bootProgram) (fun _ => rfl)
    (steinerUnaryWeightedControlsMachine_run total)
  rw [first,last] at lifted
  simp only [bootControlsTag,bootPut,input,answer,encodeSteinerUnaryWeightedControls,List.map_replicate] at lifted
  exact lifted

private theorem bootControlClock_eval (n : ℕ) :
    steinerUnaryWeightedControlsMachine_polytime.time.eval n = steinerUnaryWeightedControlsTime n := by
  simp only [steinerUnaryWeightedControlsMachine_polytime,steinerUnaryThinLoadFuelMachine_polytime,Polynomial.eval_add,
    Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_C,Polynomial.eval_X,Polynomial.eval_comp,
    steinerUnaryWeightedControlsTime,steinerUnaryThinLoadFuelTime]

private theorem bootControlClock_mono : Monotone steinerUnaryWeightedControlsTime := by
  intro a b ordered
  rw [← bootControlClock_eval,← bootControlClock_eval]
  rw [Polynomial.eval_eq_sum_range,Polynomial.eval_eq_sum_range]
  exact Finset.sum_le_sum (fun _ _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ordered _))

private noncomputable def bootRunPrepare {n : ℕ} (prices : List ((Fin n × Fin n) × Option ℕ)) :
    let words := steinerWeightedPriceWords prices
    let costs := encodeSteinerUnaryWeightedInitialCosts words
    let total := steinerWeightedPriceTotal prices
    let table := encodeSteinerUnaryWeightedStateTable (steinerWeightedInitialRowsFromPrices prices)
    BootRun (bootCfg (some bootPriceStart) {input := encodeSteinerUnaryWeightedBoot prices})
      (bootCfg (some (.move .emitTable)) {
        controls := (steinerUnaryWeightedControlsAnswer total).map bootControlSymbol
        stored := (table.map bootPriceSymbol).reverse})
      (8*(encodeSteinerUnaryWeightedBoot prices).length+3+(costs.length+1)+(total+1)+(costs.length+1)+(6*costs.length+2)+
        (table.length+1)+steinerUnaryWeightedControlsTime total) := by
  let words := steinerWeightedPriceWords prices
  let costs := encodeSteinerUnaryWeightedInitialCosts words
  let total := steinerWeightedPriceTotal prices
  let rawTable := encodeSteinerUnaryWeightedStateTable (steinerWeightedInitialRowsFromPrices prices)
  let table := rawTable.map bootPriceSymbol
  let held := List.replicate total bootControlTally
  have scan := bootRunPrice prices
  have split := bootSplit costs (List.replicate total bootPriceTally) [] (steinerUnaryWeightedPriceWords_boundary_fresh prices)
  have readTotal := bootTotal total [] (costs.map bootPriceSymbol).reverse
  have feed := bootMove .feedCosts (costs.map bootPriceSymbol).reverse {total := held}
  have init := bootRunInit words held
  have park := bootMove .parkTable table {total := held}
  have control := bootRunControls total table.reverse
  simp only [steinerUnaryWeightedPriceWordsAnswer_components,List.map_append,List.map_cons,List.map_replicate] at scan
  simp only [List.append_nil] at split readTotal
  simp only [bootSource,bootDestination,bootAfter,bootCloseMove,bootPut,bootGet,List.append_nil,List.reverse_reverse,
    List.length_reverse,table,List.length_map] at feed park
  exact bootThen (bootThen (bootThen (bootThen (bootThen (bootThen scan split) readTotal) feed) init) park) control

private def bootReturn (controls table : List BootSymbol) :
    BootRun (bootCfg (some (.move .emitTable)) {controls := controls,stored := table.reverse})
      (bootCfg none {answer := controls++bootBoundary::table}) (table.length+1+(controls.length+1)+(controls.length+1)) := by
  have first := bootMove .emitTable table.reverse {controls := controls}
  have stage := bootMove .parkControls controls {answer := bootBoundary::table}
  have last := bootMove .emitControls controls.reverse {answer := bootBoundary::table}
  simp only [bootSource,bootDestination,bootAfter,bootCloseMove,bootPut,bootGet,List.append_nil,List.reverse_reverse,
    List.length_reverse] at first stage last
  exact bootThen (bootThen first stage) last

/-- The table and controls are bounded by a single polynomial in the supplied unary cost frame. -/
theorem steinerUnaryWeightedBootAnswer_length_le {n : ℕ} (prices : List ((Fin n × Fin n) × Option ℕ)) :
    let X := (encodeSteinerUnaryWeightedBoot prices).length
    (steinerUnaryWeightedBootAnswer prices).length ≤ X^2+5*X+6 := by
  let X := (encodeSteinerUnaryWeightedPrices prices).length
  obtain ⟨wordBound,totalBound⟩ := steinerUnaryWeightedPriceWords_size_le prices
  have table := steinerUnaryWeightedInitialTableAnswer_length_le steinerWeightedFinVertexCode (steinerWeightedPriceWords prices)
  have fields : (steinerUnaryWeightedControlsAnswer (steinerWeightedPriceTotal prices)).length ≤ X^2+2*X+5 := by
    apply (steinerUnaryWeightedControlsAnswer_length_le _).trans
    gcongr
  change (encodeSteinerUnaryWeightedStateTable (steinerWeightedInitialRowsFromPrices prices)).length ≤ _ at table
  simp only [steinerUnaryWeightedBootAnswer,encodeSteinerUnaryWeightedBoot,List.length_append,List.length_cons,List.length_map]
  dsimp only [X] at fields
  omega

/-- Bound the mounting and tape transfers by the supplied unary frame length. -/
noncomputable def steinerUnaryWeightedBootTime (size : ℕ) : ℕ :=
  steinerUnaryWeightedControlsTime size+2*size^2+27*size+22

/-- The native machine returns the exact initialized table and all three weighted controls. -/
noncomputable def steinerUnaryWeightedBootMachine_run {n : ℕ} (prices : List ((Fin n × Fin n) × Option ℕ)) :
    let input := encodeSteinerUnaryWeightedBoot prices
    TM2OutputsInTime steinerUnaryWeightedBootMachine input (some (steinerUnaryWeightedBootAnswer prices))
      (steinerUnaryWeightedBootTime input.length) := by
  let X := (encodeSteinerUnaryWeightedBoot prices).length
  let words := steinerWeightedPriceWords prices
  let costs := encodeSteinerUnaryWeightedInitialCosts words
  let total := steinerWeightedPriceTotal prices
  let table := encodeSteinerUnaryWeightedStateTable (steinerWeightedInitialRowsFromPrices prices)
  let controls := steinerUnaryWeightedControlsAnswer total
  have read := bootRunPrepare prices
  have finish := bootReturn (controls.map bootControlSymbol) (table.map bootPriceSymbol)
  have all := bootThen read finish
  have size : X = (encodeSteinerUnaryWeightedPrices prices).length := List.length_map ..
  obtain ⟨wordBound,totalBound⟩ := steinerUnaryWeightedPriceWords_size_le prices
  have costsFit : costs.length ≤ X := size.symm ▸ wordBound
  have totalFits : total ≤ X := size.symm ▸ totalBound
  have tableFits : table.length ≤ 3*X := by
    have bound := steinerUnaryWeightedInitialTableAnswer_length_le steinerWeightedFinVertexCode words
    exact bound.trans (Nat.mul_le_mul_left _ costsFit)
  have controlsFit : controls.length ≤ X^2+2*X+5 := by
    apply (steinerUnaryWeightedControlsAnswer_length_le total).trans
    gcongr
  have clock := bootControlClock_mono totalFits
  change BootRun (initList _ _) (haltList _ _) _
  rw [bootInit,bootDone]
  apply bootWithin all
  simp only [List.length_map]
  change 8*X+3+(costs.length+1)+(total+1)+(costs.length+1)+(6*costs.length+2)+(table.length+1)+
    steinerUnaryWeightedControlsTime total+(table.length+1+(controls.length+1)+(controls.length+1)) ≤
      steinerUnaryWeightedControlsTime X+2*X^2+27*X+22
  omega

/-- The native bootstrap from an optional unary cost table has a uniform transition polynomial. -/
noncomputable def steinerUnaryWeightedBootMachine_polytime :
    TM2ComputableInPolyTime
      (fun request : Σ n : ℕ, List ((Fin n × Fin n) × Option ℕ) => encodeSteinerUnaryWeightedBoot request.2)
      id (fun request => steinerUnaryWeightedBootAnswer request.2) where
  tm := steinerUnaryWeightedBootMachine
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time := steinerUnaryWeightedControlsMachine_polytime.time+Polynomial.C 2*Polynomial.X^2+Polynomial.C 27*Polynomial.X+Polynomial.C 22
  outputsFun request := by
    rcases request with ⟨n,prices⟩
    simpa only [Equiv.refl,id_eq,List.map_id_fun,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X,
      Polynomial.eval_pow,bootControlClock_eval,steinerUnaryWeightedBootTime] using steinerUnaryWeightedBootMachine_run prices

end OnlineReachabilityPreservers
