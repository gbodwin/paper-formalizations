import OnlineReachabilityPreservers.SteinerUnaryBinaryWordMachine
import OnlineReachabilityPreservers.SteinerUnaryThinLoadFuelMachine
import OnlineReachabilityPreservers.SteinerBinaryWeightedInitWork
import OnlineReachabilityPreservers.SteinerStackMountedReturn

/-! Derive the weighted run's scale, ceiling word and fuel from the paid total. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

/-- The weighted fuel uses the same arithmetic as thin fuel on the total positive cost. -/
theorem steinerWeightedFuel_eq (total : ℕ) :
    steinerThinLoadFuel total = ((max 1 total).log2+1)*total+1 := by
  cases total with
  | zero => rfl
  | succ total =>
    rw [max_eq_right (Nat.succ_le_succ (Nat.zero_le total)),steinerThinLoadFuel,Nat.mul_comm]

/-- The single unary input is the sum of the paid costs. -/
def encodeSteinerUnaryWeightedControls (total : ℕ) : List (Option Bool) := List.replicate total (some true)

/-- The control output gives unary fuel, the low-first ceiling, then unary supply. -/
def steinerUnaryWeightedControlsAnswer (total : ℕ) : List (Option Bool) :=
  let scale := max 1 total
  encodeSteinerUnaryWeightedControls (steinerThinLoadFuel total)++none::
    (scale.bits.map some++none::encodeSteinerUnaryWeightedControls scale)

/-- All three fields match the controls of the metered weighted run. -/
theorem steinerUnaryWeightedControlsAnswer_metered (total : ℕ) :
    let control := binaryWeightedCoverControlsWithWork total
    steinerUnaryWeightedControlsAnswer total = encodeSteinerUnaryWeightedControls control.fuel++none::
      (control.ceiling.map some++none::encodeSteinerUnaryWeightedControls control.supply) := by
  have fuel := (binaryWeightedCoverControlsWithWork_spec total).2.1
  let scale := max 1 total
  have ceiling : (binaryWeightedCoverControlsWithWork total).ceiling = scale.bits := by
    unfold binaryWeightedCoverControlsWithWork
    dsimp only
    rw [(bitLengthWithWork_spec scale).1,steinerUnaryBinaryWord_metered]
  dsimp only [steinerUnaryWeightedControlsAnswer]
  rw [ceiling,fuel,steinerWeightedFuel_eq]
  rfl

private abbrev ControlFuel := steinerUnaryThinLoadFuelMachine
private abbrev ControlWord := steinerUnaryBinaryWordMachine
private instance : Fintype ControlFuel.Λ := ControlFuel.ΛFin
private instance : Fintype ControlFuel.σ := ControlFuel.σFin
private instance : Fintype ControlWord.Λ := ControlWord.ΛFin
private instance : Fintype ControlWord.σ := ControlWord.σFin

private abbrev ControlSymbol := Option Bool
private def controlTally : ControlSymbol := some true
private def controlTallies := encodeSteinerUnaryWeightedControls

private inductive ControlMove where
  | splitTotal | splitScale | emitScale | parkWord | emitWord | emitFuel
  deriving DecidableEq

private instance : Fintype ControlMove where
  elems := {.splitTotal,.splitScale,.emitScale,.parkWord,.emitWord,.emitFuel}
  complete := by intro part; cases part <;> simp

private inductive ControlLabel where
  | move (part : ControlMove)
  | scaleStart
  | fuel (label : ControlFuel.Λ)
  | word (label : ControlWord.Λ)
  deriving Fintype

private inductive ControlPort where
  | operand | word | fuel | input | answer | parked | base | scale
  deriving DecidableEq

private def controlSlot : ControlPort → Fin 12
  | .operand => 0
  | .word => 3
  | .fuel => 4
  | .input => 7
  | .answer => 8
  | .parked => 9
  | .base => 10
  | .scale => 11

private abbrev ControlRegister := Option ControlSymbol × ControlFuel.σ × ControlWord.σ
private abbrev ControlCode := StackMachineTag.Program (Fin 12) ControlSymbol ControlLabel ControlRegister

private def controlInitial : ControlRegister := (none,ControlFuel.initialState,ControlWord.initialState)
private def controlNext (label : ControlLabel) : ControlCode := load (fun _ => controlInitial) (goto fun _ => label)
private def controlHalt : ControlCode := load (fun _ => controlInitial) halt
private def controlPop (port : ControlPort) (rest : ControlCode) : ControlCode :=
  pop (controlSlot port) (fun _ value => (value,ControlFuel.initialState,ControlWord.initialState)) rest
private def controlPush (ports : List ControlPort) (write : ControlRegister → ControlSymbol) (rest : ControlCode) : ControlCode :=
  ports.foldr (fun port code => push (controlSlot port) write code) rest
private def controlKeep (ports : List ControlPort) (rest : ControlCode) : ControlCode :=
  controlPush ports (fun value => value.1.getD none) rest

private def controlFuelStart : ControlLabel := .fuel ControlFuel.main
private def controlWordStart : ControlLabel := .word ControlWord.main

private def controlFrom : ControlMove → ControlPort
  | .splitTotal => .input
  | .splitScale => .base
  | .emitScale => .scale
  | .parkWord => .word
  | .emitWord => .parked
  | .emitFuel => .fuel

private def controlTo : ControlMove → List ControlPort
  | .splitTotal => [.operand,.base]
  | .splitScale => [.operand,.scale]
  | .parkWord => [.parked]
  | .emitScale | .emitWord | .emitFuel => [.answer]

private def controlStamp : ControlMove → List ControlPort
  | .emitScale | .emitWord => [.answer]
  | _ => []

private def controlAfter : ControlMove → Option ControlLabel
  | .splitTotal => some controlFuelStart
  | .splitScale => some controlWordStart
  | .emitScale => some (.move .parkWord)
  | .parkWord => some (.move .emitWord)
  | .emitWord => some (.move .emitFuel)
  | .emitFuel => none

private def controlFuelTag :
    StackMachineTag Bool ControlSymbol ControlFuel.Λ ControlLabel ControlFuel.σ ControlRegister where
  writeSymbol := some
  readSymbol := id
  writeLabel := .fuel
  writeRegister := fun r => (none,r,ControlWord.initialState)
  readRegister := fun r => r.2.1
  read_written_symbol := fun _ => rfl
  read_written_register := fun _ => rfl

private def controlWordTag :
    StackMachineTag Bool ControlSymbol ControlWord.Λ ControlLabel ControlWord.σ ControlRegister where
  writeSymbol := some
  readSymbol := id
  writeLabel := .word
  writeRegister := fun r => (none,ControlFuel.initialState,r)
  readRegister := fun r => r.2.2
  read_written_symbol := fun _ => rfl
  read_written_register := fun _ => rfl

private def controlFuelSlots : Fin 7 ↪ Fin 12 where
  toFun i := i.castLE (by decide)
  inj' := fun _ _ same => Fin.ext (congrArg (Fin.val : Fin 12 → ℕ) same)

private def controlWordSlots : Fin 4 ↪ Fin 12 where
  toFun i := i.castLE (by decide)
  inj' := fun _ _ same => Fin.ext (congrArg (Fin.val : Fin 12 → ℕ) same)

private def controlProgram : ControlLabel → ControlCode
  | .move part => controlPop (controlFrom part) <|
      branch (fun r => r.1.isSome)
        (controlKeep (controlTo part) (controlNext (.move part)))
        (controlPush (controlStamp part) (fun _ => none) ((controlAfter part).elim controlHalt controlNext))
  | .scaleStart => controlPop .base <|
      branch (fun r => r.1.isSome)
        (controlKeep [.operand,.scale] (controlNext (.move .splitScale)))
        (controlPush [.operand,.scale] (fun _ => controlTally) (controlNext controlWordStart))
  | .fuel label => StackIndexEmbedding.statement controlFuelSlots
      (controlFuelTag.returningStatement .scaleStart (ControlFuel.m label))
  | .word label => StackIndexEmbedding.statement controlWordSlots
      (controlWordTag.returningStatement (.move .emitScale) (ControlWord.m label))

/-- Compute all three exact weighted controls natively from one unary total. -/
abbrev steinerUnaryWeightedControlsMachine : FinTM2 where
  K := Fin 12
  k₀ := 7
  k₁ := 8
  Γ _ := ControlSymbol
  Λ := ControlLabel
  main := .move .splitTotal
  σ := ControlRegister
  initialState := controlInitial
  m := controlProgram

@[ext]
private structure ControlTapes where
  operand : List ControlSymbol := []
  word : List ControlSymbol := []
  fuel : List ControlSymbol := []
  input : List ControlSymbol := []
  answer : List ControlSymbol := []
  parked : List ControlSymbol := []
  base : List ControlSymbol := []
  scale : List ControlSymbol := []

private def controlGet (tapes : ControlTapes) : ControlPort → List ControlSymbol
  | .operand => tapes.operand
  | .word => tapes.word
  | .fuel => tapes.fuel
  | .input => tapes.input
  | .answer => tapes.answer
  | .parked => tapes.parked
  | .base => tapes.base
  | .scale => tapes.scale

private def controlPut (tapes : ControlTapes) (port : ControlPort) (word : List ControlSymbol) : ControlTapes :=
  match port with
  | .operand => {tapes with operand := word}
  | .word => {tapes with word := word}
  | .fuel => {tapes with fuel := word}
  | .input => {tapes with input := word}
  | .answer => {tapes with answer := word}
  | .parked => {tapes with parked := word}
  | .base => {tapes with base := word}
  | .scale => {tapes with scale := word}

private def controlStacks (tapes : ControlTapes) : Fin 12 → List ControlSymbol :=
  ![tapes.operand,[],[],tapes.word,tapes.fuel,[],[],tapes.input,tapes.answer,tapes.parked,tapes.base,tapes.scale]

private def controlCfg (label : Option ControlLabel) (tapes : ControlTapes) : steinerUnaryWeightedControlsMachine.Cfg :=
  ⟨label,controlInitial,controlStacks tapes⟩

private abbrev ControlRun (a b : steinerUnaryWeightedControlsMachine.Cfg) (time : ℕ) :=
  EvalsToInTime steinerUnaryWeightedControlsMachine.step a (some b) time

private def controlOne {a b : steinerUnaryWeightedControlsMachine.Cfg}
    (step : steinerUnaryWeightedControlsMachine.step a = some b) : ControlRun a b 1 := ⟨⟨1,step⟩,le_rfl⟩

private def controlThen {a b c : steinerUnaryWeightedControlsMachine.Cfg} {x y : ℕ}
    (first : ControlRun a b x) (second : ControlRun b c y) : ControlRun a c (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ first second

private def controlWithin {a b : steinerUnaryWeightedControlsMachine.Cfg} {x y : ℕ}
    (run : ControlRun a b x) (fits : x ≤ y) : ControlRun a b y :=
  ⟨run.toEvalsTo,run.steps_le_m.trans fits⟩

private theorem controlTapeRead (words : ControlTapes) (port : ControlPort) :
    controlStacks words (controlSlot port) = controlGet words port := by
  cases port <;> rfl

private theorem controlTapeWrite (words : ControlTapes) (port : ControlPort) (data : List ControlSymbol) :
    Function.update (controlStacks words) (controlSlot port) data =
      controlStacks (controlPut words port data) := by
  cases port <;> funext i <;> fin_cases i <;> rfl

private theorem controlGetPut (words : ControlTapes) (port read : ControlPort) (data : List ControlSymbol) :
    controlGet (controlPut words port data) read = if read = port then data else controlGet words read := by
  cases port <;> cases read <;> rfl

private theorem controlPutPut (words : ControlTapes) (port : ControlPort)
    (first second : List ControlSymbol) :
    controlPut (controlPut words port first) port second = controlPut words port second := by
  cases port <;> rfl

private theorem controlTapesEq {a b : ControlTapes} (equal : ∀ port, controlGet a port = controlGet b port) :
    a = b :=
  ControlTapes.ext
    (equal .operand) (equal .word) (equal .fuel) (equal .input) (equal .answer) (equal .parked) (equal .base) (equal .scale)

private def controlPrepend (ports : List ControlPort) (data : List ControlSymbol)
    (words : ControlTapes) : ControlTapes :=
  ports.foldl (fun ws port => controlPut ws port (data++controlGet ws port)) words

private theorem controlPrependRead (ports : List ControlPort) (unique : ports.Nodup)
    (data : List ControlSymbol) (words : ControlTapes) (port : ControlPort) :
    controlGet (controlPrepend ports data words) port =
      if port ∈ ports then data++controlGet words port else controlGet words port := by
  induction ports generalizing words with
  | nil => simp [controlPrepend]
  | cons first rest ih =>
    let next := controlPut words first (data++controlGet words first)
    have separate := List.nodup_cons.mp unique
    change controlGet (controlPrepend rest data next) port =
      if port ∈ first::rest then data++controlGet words port else controlGet words port
    rw [ih separate.2,controlGetPut]
    by_cases same : port = first
    · subst port; simp [separate.1]
    · simp [same,List.mem_cons]

private theorem controlPrependEmpty (ports : List ControlPort) (unique : ports.Nodup) (words : ControlTapes) :
    controlPrepend ports [] words = words := by
  apply controlTapesEq
  intro port
  simp only [controlPrependRead ports unique,List.nil_append,ite_self]

private theorem controlPrependAppend (ports : List ControlPort) (unique : ports.Nodup)
    (first second : List ControlSymbol) (words : ControlTapes) :
    controlPrepend ports first (controlPrepend ports second words) = controlPrepend ports (first++second) words := by
  apply controlTapesEq
  intro port
  by_cases present : port ∈ ports <;> simp [controlPrependRead ports unique,present,List.append_assoc]

private theorem controlPrependWrite (ports : List ControlPort) (unique : ports.Nodup)
    (part : ControlPort) (apart : part ∉ ports) (prefixWord data : List ControlSymbol) (words : ControlTapes) :
    controlPrepend ports prefixWord (controlPut words part data) =
      controlPut (controlPrepend ports prefixWord words) part data := by
  apply controlTapesEq
  intro port
  by_cases same : port = part
  · subst port
    simp [controlPrependRead ports unique,controlGetPut,apart]
  · simp [controlPrependRead ports unique,controlGetPut,same]

private theorem controlPushStep (ports : List ControlPort) (write : ControlRegister → ControlSymbol)
    (rest : ControlCode) (register : ControlRegister) (tapes : ControlTapes) :
    TM2.stepAux (controlPush ports write rest) register (controlStacks tapes) =
      TM2.stepAux rest register (controlStacks (controlPrepend ports [write register] tapes)) := by
  induction ports generalizing tapes with
  | nil => rfl
  | cons port ports ih =>
    change TM2.stepAux (controlPush ports write rest) register (Function.update (controlStacks tapes)
      (controlSlot port) (write register::controlStacks tapes (controlSlot port))) = _
    rw [controlTapeRead,controlTapeWrite]
    exact ih _

private theorem controlMoveUnique (part : ControlMove) : (controlTo part).Nodup := by
  cases part <;> decide +revert

private theorem controlMoveApart (part : ControlMove) : controlFrom part ∉ controlTo part := by
  cases part <;> decide +revert

private theorem controlMoveOne (part : ControlMove) (symbol : ControlSymbol) (tail : List ControlSymbol) (tapes : ControlTapes) :
    steinerUnaryWeightedControlsMachine.step
      (controlCfg (some (.move part)) (controlPut tapes (controlFrom part) (symbol::tail))) =
      some (controlCfg (some (.move part))
        (controlPut (controlPrepend (controlTo part) [symbol] tapes) (controlFrom part) tail)) := by
  change some (TM2.stepAux (controlProgram (.move part)) controlInitial
    (controlStacks (controlPut tapes (controlFrom part) (symbol::tail)))) = _
  simp only [controlProgram,controlPop,TM2.stepAux,controlTapeRead,controlGetPut,ite_true,
    List.head?_cons,List.tail_cons,Option.isSome_some,Bool.cond_true,controlTapeWrite,controlPutPut]
  rw [controlKeep,controlPushStep]
  change some (TM2.stepAux (controlNext (.move part)) _
    (controlStacks (controlPrepend (controlTo part) [symbol] (controlPut tapes (controlFrom part) tail)))) = _
  rw [controlPrependWrite _ (controlMoveUnique part) _ (controlMoveApart part)]
  rfl

private theorem controlMoveLast (part : ControlMove) (tapes : ControlTapes) :
    steinerUnaryWeightedControlsMachine.step (controlCfg (some (.move part)) (controlPut tapes (controlFrom part) [])) =
      some (controlCfg (controlAfter part) (controlPrepend (controlStamp part) [none] (controlPut tapes (controlFrom part) []))) := by
  change some (TM2.stepAux (controlProgram (.move part)) controlInitial (controlStacks (controlPut tapes (controlFrom part) []))) = _
  simp only [controlProgram,controlPop,TM2.stepAux,controlTapeRead,controlGetPut,ite_true,
    List.head?_nil,List.tail_nil,Option.isSome_none,Bool.cond_false,controlTapeWrite,controlPutPut]
  rw [controlPushStep]
  cases controlAfter part <;> rfl

private def controlMove (part : ControlMove) (word : List ControlSymbol) (tapes : ControlTapes) :
    ControlRun (controlCfg (some (.move part)) (controlPut tapes (controlFrom part) word))
      (controlCfg (controlAfter part) (controlPrepend (controlStamp part) [none] (controlPut
        (controlPrepend (controlTo part) word.reverse tapes) (controlFrom part) []))) (word.length+1) := by
  induction word generalizing tapes with
  | nil =>
    rw [List.reverse_nil,controlPrependEmpty _ (controlMoveUnique part)]
    exact controlOne (controlMoveLast part tapes)
  | cons symbol word ih =>
    have first := controlOne (controlMoveOne part symbol word tapes)
    have all := controlThen first (ih (controlPrepend (controlTo part) [symbol] tapes))
    rw [controlPrependAppend _ (controlMoveUnique part)] at all
    simpa only [List.reverse_cons,List.length_cons,Nat.add_comm] using all

private theorem controlScaleFirst (tail fuel : List ControlSymbol) :
    steinerUnaryWeightedControlsMachine.step (controlCfg (some .scaleStart) {base := controlTally::tail,fuel := fuel}) =
      some (controlCfg (some (.move .splitScale))
        {base := tail,fuel := fuel,operand := [controlTally],scale := [controlTally]}) := by
  change some (TM2.stepAux (controlProgram .scaleStart) controlInitial (controlStacks _)) = _
  simp only [controlProgram,controlPop,TM2.stepAux,controlTapeRead,controlGet,controlTapeWrite,
    List.head?_cons,List.tail_cons,Option.isSome_some,Bool.cond_true,controlPut]
  rw [controlKeep,controlPushStep]
  rfl

private theorem controlScaleZero (fuel : List ControlSymbol) :
    steinerUnaryWeightedControlsMachine.step (controlCfg (some .scaleStart) {fuel := fuel}) =
      some (controlCfg (some controlWordStart) {fuel := fuel,operand := [controlTally],scale := [controlTally]}) := by
  change some (TM2.stepAux (controlProgram .scaleStart) controlInitial (controlStacks _)) = _
  simp only [controlProgram,controlPop,TM2.stepAux,controlTapeRead,controlGet,controlTapeWrite,
    List.head?_nil,List.tail_nil,Option.isSome_none,Bool.cond_false,controlPut]
  rw [controlPushStep]
  rfl

private theorem controlTalliesLength (n : ℕ) : (controlTallies n).length = n := List.length_replicate ..

private theorem controlTalliesReverse (n : ℕ) : (controlTallies n).reverse = controlTallies n :=
  List.reverse_replicate ..

private theorem controlTalliesSucc (n : ℕ) : controlTallies n++[controlTally] = controlTallies (n+1) := by
  simp only [controlTallies,encodeSteinerUnaryWeightedControls,List.replicate_add,List.replicate_one,controlTally]

private def controlScale (total : ℕ) (fuel : List ControlSymbol) :
    ControlRun (controlCfg (some .scaleStart) {base := controlTallies total,fuel := fuel})
      (controlCfg (some controlWordStart) {fuel := fuel,operand := controlTallies (max 1 total),scale := controlTallies (max 1 total)})
      (max 1 total+1) := by
  cases total with
  | zero => exact controlWithin (controlOne (controlScaleZero fuel)) (by decide)
  | succ total =>
    have first := controlOne (controlScaleFirst (controlTallies total) fuel)
    have scan := controlMove .splitScale (controlTallies total) {fuel := fuel,operand := [controlTally],scale := [controlTally]}
    have run := controlThen first scan
    have scale : max 1 (total+1) = total+1 := max_eq_right (Nat.succ_le_succ (Nat.zero_le _))
    have base : controlTally::controlTallies total = controlTallies (total+1) := by
      simp only [controlTally,controlTallies,encodeSteinerUnaryWeightedControls,List.replicate_succ]
    rw [base] at run
    rw [scale]
    simpa only [controlFrom,controlTo,controlStamp,controlAfter,controlPut,controlPrepend,controlGet,List.foldl_cons,
      List.foldl_nil,controlTalliesReverse,controlTalliesSucc,controlTalliesLength,Nat.add_left_comm,Nat.add_assoc] using run

private theorem controlInit (word : List ControlSymbol) :
    initList steinerUnaryWeightedControlsMachine word = controlCfg (some (.move .splitTotal)) {input := word} := by
  apply congrArg (fun stk : Fin 12 → List ControlSymbol => (⟨some (.move .splitTotal),controlInitial,stk⟩ :
    steinerUnaryWeightedControlsMachine.Cfg))
  funext i
  fin_cases i <;> rfl

private theorem controlDone (word : List ControlSymbol) :
    haltList steinerUnaryWeightedControlsMachine word = controlCfg none {answer := word} := by
  apply congrArg (fun stk : Fin 12 → List ControlSymbol => (⟨none,controlInitial,stk⟩ :
    steinerUnaryWeightedControlsMachine.Cfg))
  funext i
  fin_cases i <;> rfl

private theorem controlTalliesMap (n : ℕ) :
    (encodeSteinerUnaryProductCount n).map some = controlTallies n := by
  simp only [encodeSteinerUnaryProductCount,controlTallies,encodeSteinerUnaryWeightedControls,List.map_replicate]

private def controlSplit (total : ℕ) :
    ControlRun (controlCfg (some (.move .splitTotal)) {input := controlTallies total})
      (controlCfg (some controlFuelStart) {operand := controlTallies total,base := controlTallies total}) (total+1) := by
  have run := controlMove .splitTotal (controlTallies total) {}
  simpa only [controlFrom,controlTo,controlAfter,controlStamp,controlPut,controlPrepend,controlGet,List.foldl_cons,
    List.foldl_nil,List.append_nil,controlTalliesReverse,controlTalliesLength] using run

private theorem controlFuelPassive (base : List ControlSymbol) (i : Fin 7) :
    controlStacks {base := base} (controlFuelSlots i) = [] := by
  fin_cases i <;> rfl

private theorem controlFuelMount (base : List ControlSymbol) (port : Fin 7) (host : ControlPort)
    (same : controlFuelSlots port = controlSlot host) (word : List Bool) (cfg : ControlFuel.Cfg)
    (label : ControlLabel) (atLabel : (controlFuelTag.returningConfiguration .scaleStart cfg).l = some label)
    (atRegister : controlFuelTag.writeRegister cfg.var = controlInitial)
    (atTapes : ∀ i, cfg.stk i = if i = port then word else []) :
    StackIndexEmbedding.mountedReturn controlFuelSlots controlFuelTag .scaleStart (controlStacks {base := base}) cfg =
      controlCfg (some label) (controlPut {base := base} host (word.map some)) := by
  rw [StackIndexEmbedding.mountedReturn_mappedSingleton controlFuelSlots controlFuelTag .scaleStart _
    (controlFuelPassive base) cfg port word label _ atLabel atRegister atTapes,same,controlTapeWrite]
  rfl

private noncomputable def controlRunFuel (total : ℕ) (base : List ControlSymbol) :
    ControlRun (controlCfg (some controlFuelStart) {operand := controlTallies total,base := base})
      (controlCfg (some .scaleStart) {fuel := controlTallies (steinerThinLoadFuel total),base := base})
      (steinerUnaryThinLoadFuelTime total) := by
  have first := controlFuelMount base 0 .operand rfl (encodeSteinerUnaryProductCount total)
    (initList ControlFuel (encodeSteinerUnaryProductCount total)) controlFuelStart rfl rfl (fun _ => rfl)
  have last := controlFuelMount base 4 .fuel rfl (encodeSteinerUnaryProductCount (steinerThinLoadFuel total))
    (haltList ControlFuel (encodeSteinerUnaryProductCount (steinerThinLoadFuel total))) .scaleStart rfl rfl (fun _ => rfl)
  have lifted := StackIndexEmbedding.mountedReturn_run controlFuelSlots controlFuelTag .scaleStart (controlStacks {base := base})
    (base := ControlFuel.m) (host := controlProgram) (fun _ => rfl) (steinerUnaryThinLoadFuelMachine_run total)
  rw [first,last] at lifted
  simp only [controlTalliesMap,controlPut] at lifted
  exact lifted

private theorem controlWordPassive (fuel scale : List ControlSymbol) (i : Fin 4) :
    controlStacks {fuel := fuel,scale := scale} (controlWordSlots i) = [] := by
  fin_cases i <;> rfl

private theorem controlWordMount (fuel scale : List ControlSymbol) (port : Fin 4) (host : ControlPort)
    (same : controlWordSlots port = controlSlot host) (word : List Bool) (cfg : ControlWord.Cfg)
    (label : ControlLabel) (atLabel : (controlWordTag.returningConfiguration (.move .emitScale) cfg).l = some label)
    (atRegister : controlWordTag.writeRegister cfg.var = controlInitial)
    (atTapes : ∀ i, cfg.stk i = if i = port then word else []) :
    StackIndexEmbedding.mountedReturn controlWordSlots controlWordTag (.move .emitScale)
        (controlStacks {fuel := fuel,scale := scale}) cfg =
      controlCfg (some label) (controlPut {fuel := fuel,scale := scale} host (word.map some)) := by
  rw [StackIndexEmbedding.mountedReturn_mappedSingleton controlWordSlots controlWordTag (.move .emitScale) _
    (controlWordPassive fuel scale) cfg port word label _ atLabel atRegister atTapes,same,controlTapeWrite]
  rfl

private noncomputable def controlRunWord (supply : ℕ) (fuel scale : List ControlSymbol) :
    ControlRun (controlCfg (some controlWordStart) {operand := controlTallies supply,fuel := fuel,scale := scale})
      (controlCfg (some (.move .emitScale)) {word := supply.bits.map some,fuel := fuel,scale := scale}) (4*supply+2) := by
  have first := controlWordMount fuel scale 0 .operand rfl (encodeSteinerUnaryProductCount supply)
    (initList ControlWord (encodeSteinerUnaryProductCount supply)) controlWordStart rfl rfl (fun _ => rfl)
  have last := controlWordMount fuel scale 3 .word rfl supply.bits
    (haltList ControlWord supply.bits) (.move .emitScale) rfl rfl (fun _ => rfl)
  have lifted := StackIndexEmbedding.mountedReturn_run controlWordSlots controlWordTag (.move .emitScale)
    (controlStacks {fuel := fuel,scale := scale})
    (base := ControlWord.m) (host := controlProgram) (fun _ => rfl) (steinerUnaryBinaryWordMachine_run supply)
  rw [first,last,controlTalliesMap] at lifted
  exact lifted

private def controlEmit (supply fuel : ℕ) (word : List ControlSymbol) :
    ControlRun (controlCfg (some (.move .emitScale)) {word := word,fuel := controlTallies fuel,scale := controlTallies supply})
      (controlCfg none {answer := controlTallies fuel++none::(word++none::controlTallies supply)})
      (supply+1+(word.length+1)+(word.length+1)+(fuel+1)) := by
  have scale := controlMove .emitScale (controlTallies supply) {word := word,fuel := controlTallies fuel}
  have park := controlMove .parkWord word {fuel := controlTallies fuel,answer := none::controlTallies supply}
  have bits := controlMove .emitWord word.reverse {fuel := controlTallies fuel,answer := none::controlTallies supply}
  have tally := controlMove .emitFuel (controlTallies fuel) {answer := none::(word++none::controlTallies supply)}
  simp only [controlFrom,controlTo,controlAfter,controlStamp,controlPut,controlPrepend,controlGet,List.foldl_cons,
    List.foldl_nil,List.append_nil,List.singleton_append,controlTalliesReverse,controlTalliesLength,List.reverse_reverse,
    List.length_reverse] at scale park bits tally
  exact controlThen (controlThen (controlThen scale park) bits) tally

/-- At total X, add a quadratic tape-handling bound to the native fuel child clock. -/
noncomputable def steinerUnaryWeightedControlsTime (total : ℕ) : ℕ :=
  steinerUnaryThinLoadFuelTime total+total^2+9*total+17

/-- Exact native weighted controls from the sum of the paid costs. -/
noncomputable def steinerUnaryWeightedControlsMachine_run (total : ℕ) :
    TM2OutputsInTime steinerUnaryWeightedControlsMachine (encodeSteinerUnaryWeightedControls total)
      (some (steinerUnaryWeightedControlsAnswer total)) (steinerUnaryWeightedControlsTime total) := by
  let S := max 1 total
  let F := steinerThinLoadFuel total
  let W := S.bits.map some
  have first := controlSplit total
  have fuel := controlRunFuel total (controlTallies total)
  have scale := controlScale total (controlTallies F)
  have word := controlRunWord S (controlTallies F) (controlTallies S)
  have emit := controlEmit S F W
  have all := controlThen (controlThen (controlThen (controlThen first fuel) scale) word) emit
  change ControlRun (initList _ _) (haltList _ _) _
  rw [controlInit,controlDone]
  apply controlWithin all
  have scaleFits : S ≤ total+1 := max_le (Nat.le_add_left _ _) (Nat.le_add_right _ _)
  have fuelFits : F ≤ total^2+1 := by simpa only [pow_two] using steinerThinLoadFuel_le total
  have wordFits : W.length ≤ S := by
    rw [List.length_map,Nat.size_eq_bits_len]
    exact Nat.size_le.mpr Nat.lt_two_pow_self
  change total+1+steinerUnaryThinLoadFuelTime total+(S+1)+(4*S+2)+(S+1+(W.length+1)+(W.length+1)+(F+1))
    ≤ steinerUnaryThinLoadFuelTime total+total^2+9*total+17
  omega

/-- The control fields have quadratic total output length in the paid unary total. -/
theorem steinerUnaryWeightedControlsAnswer_length_le (total : ℕ) :
    (steinerUnaryWeightedControlsAnswer total).length ≤ total^2+2*total+5 := by
  let scale := max 1 total
  have scaleFits : scale ≤ total+1 := max_le (Nat.le_add_left _ _) (Nat.le_add_right _ _)
  have fuelFits : steinerThinLoadFuel total ≤ total^2+1 := by simpa only [pow_two] using steinerThinLoadFuel_le total
  have wordFits : scale.bits.length ≤ scale := by
    rw [Nat.size_eq_bits_len]
    exact Nat.size_le.mpr Nat.lt_two_pow_self
  change (controlTallies (steinerThinLoadFuel total)++none::(scale.bits.map some++none::controlTallies scale)).length ≤ _
  simp only [List.length_append,List.length_cons,List.length_map,controlTalliesLength]
  omega

/-- The weighted controls use a polynomial in the unary length of the total paid cost. -/
noncomputable def steinerUnaryWeightedControlsMachine_polytime :
    TM2ComputableInPolyTime encodeSteinerUnaryWeightedControls id steinerUnaryWeightedControlsAnswer where
  tm := steinerUnaryWeightedControlsMachine
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time := steinerUnaryThinLoadFuelMachine_polytime.time+Polynomial.X^2+Polynomial.C 9*Polynomial.X+Polynomial.C 17
  outputsFun total := by
    simpa only [Equiv.refl,id_eq,List.map_id_fun,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_C,
      Polynomial.eval_X,encodeSteinerUnaryWeightedControls,List.length_replicate,steinerUnaryWeightedControlsTime,
      steinerUnaryThinLoadFuelMachine_polytime,Polynomial.eval_comp,steinerUnaryThinLoadFuelTime] using
      steinerUnaryWeightedControlsMachine_run total

end OnlineReachabilityPreservers
