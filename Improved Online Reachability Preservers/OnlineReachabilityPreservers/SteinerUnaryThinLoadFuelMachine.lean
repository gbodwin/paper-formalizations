import Mathlib.Algebra.Polynomial.Eval.Degree
import OnlineReachabilityPreservers.SteinerStackFrame
import OnlineReachabilityPreservers.SteinerStackReturn
import OnlineReachabilityPreservers.SteinerUnaryBitWidthMachine
import OnlineReachabilityPreservers.SteinerUnaryProductMachine

/-! Compute the exact original fuel for a thin cover update from the unary arc count. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

/-- The fuel in the reference thin cover step, including its final separator test. -/
def steinerThinLoadFuel (arcs : ℕ) : ℕ := arcs*(arcs.log2+1)+1

/-- The bit width is the required factor at positive arc counts. At zero the product vanishes. -/
theorem steinerThinLoadFuel_eq_size (arcs : ℕ) : steinerThinLoadFuel arcs = arcs*arcs.size+1 := by
  by_cases empty : arcs = 0
  · simp [steinerThinLoadFuel,empty]
  have width : arcs.size = arcs.log2+1 := by
    apply Nat.le_antisymm
    · exact Nat.size_le.mpr ((Nat.log2_lt empty).mp (Nat.lt_succ_self _))
    · exact Nat.succ_le_iff.mpr (Nat.lt_size.mpr (Nat.log2_self_le empty))
  simp only [steinerThinLoadFuel,width]

/-- The generated unary fuel is bounded by a quadratic in the unary arc count. -/
theorem steinerThinLoadFuel_le (arcs : ℕ) : steinerThinLoadFuel arcs ≤ arcs*arcs+1 := by
  rw [steinerThinLoadFuel_eq_size]
  exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.size_le.mpr Nat.lt_two_pow_self)) 1

private abbrev ThinFuelWidth := steinerUnaryBitWidthMachine
private abbrev ThinFuelProduct := steinerUnaryProductMachine
private instance : Fintype ThinFuelWidth.Λ := ThinFuelWidth.ΛFin
private instance : Fintype ThinFuelWidth.σ := ThinFuelWidth.σFin
private instance : Fintype ThinFuelProduct.Λ := ThinFuelProduct.ΛFin
private instance : Fintype ThinFuelProduct.σ := ThinFuelProduct.σFin

private inductive ThinFuelMove where
  | archive | restore | feedWidth | feedBase
  deriving DecidableEq

private instance : Fintype ThinFuelMove where
  elems := {.archive,.restore,.feedWidth,.feedBase}
  complete := by intro part; cases part <;> simp

private inductive ThinFuelLabel where
  | move (part : ThinFuelMove) | endOperand | betweenOperands | stamp
  | width (label : ThinFuelWidth.Λ) | product (label : ThinFuelProduct.Λ)
  deriving Fintype

private inductive ThinFuelPort where
  | live | measured | answer | base | saved
  deriving DecidableEq

private def thinFuelSlot : ThinFuelPort → Fin 7
  | .live => 0
  | .measured => 2
  | .answer => 4
  | .base => 5
  | .saved => 6

private abbrev ThinFuelRegister := Option Bool × ThinFuelWidth.σ × ThinFuelProduct.σ
private abbrev ThinFuelCode := StackMachineTag.Program (Fin 7) Bool ThinFuelLabel ThinFuelRegister

private def thinFuelInitial : ThinFuelRegister := (none,ThinFuelWidth.initialState,ThinFuelProduct.initialState)
private def thinFuelNext (label : ThinFuelLabel) : ThinFuelCode := load (fun _ => thinFuelInitial) (goto fun _ => label)
private def thinFuelStop : ThinFuelCode := load (fun _ => thinFuelInitial) halt
private def thinFuelPop (port : ThinFuelPort) (rest : ThinFuelCode) : ThinFuelCode :=
  pop (thinFuelSlot port) (fun _ s => (s,ThinFuelWidth.initialState,ThinFuelProduct.initialState)) rest
private def thinFuelKeep (ports : List ThinFuelPort) (rest : ThinFuelCode) : ThinFuelCode :=
  ports.foldr (fun port code => push (thinFuelSlot port) (fun r => r.1.getD false) code) rest

private def thinFuelWidthStart : ThinFuelLabel := .width ThinFuelWidth.main
private def thinFuelProductStart : ThinFuelLabel := .product ThinFuelProduct.main

private def thinFuelSource : ThinFuelMove → ThinFuelPort
  | .archive => .live
  | .restore => .saved
  | .feedWidth => .measured
  | .feedBase => .base

private def thinFuelDestination : ThinFuelMove → List ThinFuelPort
  | .archive => [.base,.saved]
  | .restore | .feedWidth | .feedBase => [.live]

private def thinFuelAfter : ThinFuelMove → Option ThinFuelLabel
  | .archive => some (.move .restore)
  | .restore => some thinFuelWidthStart
  | .feedWidth => some .betweenOperands
  | .feedBase => some thinFuelProductStart

private def thinFuelWidthTag :
    StackMachineTag Bool Bool ThinFuelWidth.Λ ThinFuelLabel ThinFuelWidth.σ ThinFuelRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister r := (none,r,ThinFuelProduct.initialState)
  readRegister r := r.2.1
  writeLabel := .width
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def thinFuelProductTag :
    StackMachineTag Bool Bool ThinFuelProduct.Λ ThinFuelLabel ThinFuelProduct.σ ThinFuelRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister r := (none,ThinFuelWidth.initialState,r)
  readRegister r := r.2.2
  writeLabel := .product
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def thinFuelSlots {k : ℕ} (fits : k ≤ 7) : Fin k ↪ Fin 7 where
  toFun i := ⟨i.val,i.isLt.trans_le fits⟩
  inj' := fun _ _ same => Fin.ext (congrArg (Fin.val : Fin 7 → ℕ) same)

private def thinFuelWidthSlots : Fin 3 ↪ Fin 7 := thinFuelSlots (by decide)
private def thinFuelProductSlots : Fin 5 ↪ Fin 7 := thinFuelSlots (by decide)

private def thinFuelWidthCode : ThinFuelLabel → StackMachineTag.Program (Fin 3) Bool ThinFuelLabel ThinFuelRegister
  | .width label => thinFuelWidthTag.returningStatement .endOperand (ThinFuelWidth.m label)
  | _ => halt

private def thinFuelProductCode : ThinFuelLabel → StackMachineTag.Program (Fin 5) Bool ThinFuelLabel ThinFuelRegister
  | .product label => thinFuelProductTag.returningStatement .stamp (ThinFuelProduct.m label)
  | _ => halt

private def thinFuelProgram : ThinFuelLabel → ThinFuelCode
  | .move part => thinFuelPop (thinFuelSource part) <|
      branch (fun r => r.1.isSome)
        (thinFuelKeep (thinFuelDestination part) (thinFuelNext (.move part)))
        ((thinFuelAfter part).elim thinFuelStop thinFuelNext)
  | .endOperand => push (thinFuelSlot .live) (fun _ => false) (thinFuelNext (.move .feedWidth))
  | .betweenOperands => push (thinFuelSlot .live) (fun _ => false) (thinFuelNext (.move .feedBase))
  | .stamp => push (thinFuelSlot .answer) (fun _ => true) thinFuelStop
  | .width label => StackIndexEmbedding.statement thinFuelWidthSlots (thinFuelWidthCode (.width label))
  | .product label => StackIndexEmbedding.statement thinFuelProductSlots (thinFuelProductCode (.product label))

/-- Measure the supplied arc count, multiply it by its width, and add one tally. -/
abbrev steinerUnaryThinLoadFuelMachine : FinTM2 where
  K := Fin 7
  k₀ := 0
  k₁ := 4
  Γ _ := Bool
  Λ := ThinFuelLabel
  main := .move .archive
  σ := ThinFuelRegister
  initialState := thinFuelInitial
  m := thinFuelProgram

@[ext]
private structure ThinFuelWords where
  live : List Bool := []
  measured : List Bool := []
  answer : List Bool := []
  base : List Bool := []
  saved : List Bool := []

private def thinFuelGet (words : ThinFuelWords) : ThinFuelPort → List Bool
  | .live => words.live
  | .measured => words.measured
  | .answer => words.answer
  | .base => words.base
  | .saved => words.saved

private def thinFuelPut (words : ThinFuelWords) (port : ThinFuelPort) (word : List Bool) : ThinFuelWords :=
  match port with
  | .live => {words with live := word}
  | .measured => {words with measured := word}
  | .answer => {words with answer := word}
  | .base => {words with base := word}
  | .saved => {words with saved := word}

private def thinFuelTapes (words : ThinFuelWords) (i : Fin 7) : List Bool :=
  if i = 0 then words.live else if i = 2 then words.measured else if i = 4 then words.answer
  else if i = 5 then words.base else if i = 6 then words.saved else []

private def thinFuelCfg (label : Option ThinFuelLabel) (words : ThinFuelWords) : steinerUnaryThinLoadFuelMachine.Cfg :=
  ⟨label,thinFuelInitial,thinFuelTapes words⟩

private abbrev ThinFuelRun (a b : steinerUnaryThinLoadFuelMachine.Cfg) (time : ℕ) :=
  EvalsToInTime steinerUnaryThinLoadFuelMachine.step a (some b) time

private def thinFuelOne {a b : steinerUnaryThinLoadFuelMachine.Cfg}
    (step : steinerUnaryThinLoadFuelMachine.step a = some b) : ThinFuelRun a b 1 :=
  ⟨⟨1,step⟩,le_rfl⟩

private def thinFuelThen {a b c : steinerUnaryThinLoadFuelMachine.Cfg} {x y : ℕ}
    (first : ThinFuelRun a b x) (second : ThinFuelRun b c y) : ThinFuelRun a c (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ first second

private def thinFuelWithin {a b : steinerUnaryThinLoadFuelMachine.Cfg} {x y : ℕ}
    (run : ThinFuelRun a b x) (fits : x ≤ y) : ThinFuelRun a b y := ⟨run.toEvalsTo,run.steps_le_m.trans fits⟩

private theorem thinFuelTapeRead (words : ThinFuelWords) (port : ThinFuelPort) :
    thinFuelTapes words (thinFuelSlot port) = thinFuelGet words port := by
  cases port <;> rfl

private theorem thinFuelTapeWrite (words : ThinFuelWords) (port : ThinFuelPort) (data : List Bool) :
    Function.update (thinFuelTapes words) (thinFuelSlot port) data =
      thinFuelTapes (thinFuelPut words port data) := by
  cases port <;> funext i <;> fin_cases i <;> rfl

private theorem thinFuelGetPut (words : ThinFuelWords) (port read : ThinFuelPort) (data : List Bool) :
    thinFuelGet (thinFuelPut words port data) read = if read = port then data else thinFuelGet words read := by
  cases port <;> cases read <;> rfl

private theorem thinFuelPutPut (words : ThinFuelWords) (port : ThinFuelPort)
    (first second : List Bool) :
    thinFuelPut (thinFuelPut words port first) port second = thinFuelPut words port second := by
  cases port <;> rfl

private theorem thinFuelWordsEq {a b : ThinFuelWords} (equal : ∀ port, thinFuelGet a port = thinFuelGet b port) :
    a = b :=
  ThinFuelWords.ext
    (equal .live) (equal .measured) (equal .answer) (equal .base) (equal .saved)

private def thinFuelPrepend (ports : List ThinFuelPort) (data : List Bool)
    (words : ThinFuelWords) : ThinFuelWords :=
  ports.foldl (fun ws port => thinFuelPut ws port (data++thinFuelGet ws port)) words

private theorem thinFuelPrependRead (ports : List ThinFuelPort) (unique : ports.Nodup)
    (data : List Bool) (words : ThinFuelWords) (port : ThinFuelPort) :
    thinFuelGet (thinFuelPrepend ports data words) port =
      if port ∈ ports then data++thinFuelGet words port else thinFuelGet words port := by
  induction ports generalizing words with
  | nil => simp [thinFuelPrepend]
  | cons first rest ih =>
    let next := thinFuelPut words first (data++thinFuelGet words first)
    have separate := List.nodup_cons.mp unique
    change thinFuelGet (thinFuelPrepend rest data next) port =
      if port ∈ first::rest then data++thinFuelGet words port else thinFuelGet words port
    rw [ih separate.2,thinFuelGetPut]
    by_cases same : port = first
    · subst port; simp [separate.1]
    · simp [same,List.mem_cons]

private theorem thinFuelPrependEmpty (ports : List ThinFuelPort) (unique : ports.Nodup) (words : ThinFuelWords) :
    thinFuelPrepend ports [] words = words := by
  apply thinFuelWordsEq
  intro port
  simp only [thinFuelPrependRead ports unique,List.nil_append,ite_self]

private theorem thinFuelPrependAppend (ports : List ThinFuelPort) (unique : ports.Nodup)
    (first second : List Bool) (words : ThinFuelWords) :
    thinFuelPrepend ports first (thinFuelPrepend ports second words) = thinFuelPrepend ports (first++second) words := by
  apply thinFuelWordsEq
  intro port
  by_cases present : port ∈ ports <;> simp [thinFuelPrependRead ports unique,present,List.append_assoc]

private theorem thinFuelPrependWrite (ports : List ThinFuelPort) (unique : ports.Nodup)
    (part : ThinFuelPort) (apart : part ∉ ports) (prefixWord data : List Bool) (words : ThinFuelWords) :
    thinFuelPrepend ports prefixWord (thinFuelPut words part data) =
      thinFuelPut (thinFuelPrepend ports prefixWord words) part data := by
  apply thinFuelWordsEq
  intro port
  by_cases same : port = part
  · subst port
    simp [thinFuelPrependRead ports unique,thinFuelGetPut,apart]
  · simp [thinFuelPrependRead ports unique,thinFuelGetPut,same]

private theorem thinFuelKeepStepAux (ports : List ThinFuelPort) (symbol : Bool)
    (rest : ThinFuelCode) (words : ThinFuelWords) :
    TM2.stepAux (thinFuelKeep ports rest)
        (some symbol,ThinFuelWidth.initialState,ThinFuelProduct.initialState)
        (thinFuelTapes words) =
      TM2.stepAux rest
        (some symbol,ThinFuelWidth.initialState,ThinFuelProduct.initialState)
        (thinFuelTapes (thinFuelPrepend ports [symbol] words)) := by
  induction ports generalizing words with
  | nil => rfl
  | cons port ports ih =>
    change TM2.stepAux (thinFuelKeep ports rest) _ (Function.update (thinFuelTapes words) (thinFuelSlot port)
        (symbol::thinFuelTapes words (thinFuelSlot port))) = _
    rw [thinFuelTapeRead,thinFuelTapeWrite]
    exact ih _

private theorem thinFuelMoveUnique (part : ThinFuelMove) : (thinFuelDestination part).Nodup := by
  cases part <;> decide +revert

private theorem thinFuelMoveApart (part : ThinFuelMove) : thinFuelSource part ∉ thinFuelDestination part := by
  cases part <;> decide +revert

private theorem thinFuelMoveOne (part : ThinFuelMove) (symbol : Bool) (tail : List Bool)
    (words : ThinFuelWords) :
    steinerUnaryThinLoadFuelMachine.step
      (thinFuelCfg (some (.move part)) (thinFuelPut words (thinFuelSource part) (symbol::tail))) =
      some (thinFuelCfg (some (.move part))
        (thinFuelPut (thinFuelPrepend (thinFuelDestination part) [symbol] words) (thinFuelSource part) tail)) := by
  change some (TM2.stepAux (thinFuelProgram (.move part)) thinFuelInitial
    (thinFuelTapes (thinFuelPut words (thinFuelSource part) (symbol::tail)))) = _
  simp only [thinFuelProgram,thinFuelPop,TM2.stepAux,thinFuelTapeRead,thinFuelGetPut,ite_true,
    List.head?_cons,List.tail_cons,Option.isSome_some,Bool.cond_true,thinFuelTapeWrite,thinFuelPutPut]
  rw [thinFuelKeepStepAux,thinFuelPrependWrite _ (thinFuelMoveUnique part) _ (thinFuelMoveApart part)]
  rfl

private theorem thinFuelMoveLast (part : ThinFuelMove) (words : ThinFuelWords) :
    steinerUnaryThinLoadFuelMachine.step
      (thinFuelCfg (some (.move part)) (thinFuelPut words (thinFuelSource part) [])) =
      some (thinFuelCfg (thinFuelAfter part) (thinFuelPut words (thinFuelSource part) [])) := by
  change some (TM2.stepAux (thinFuelProgram (.move part)) thinFuelInitial
    (thinFuelTapes (thinFuelPut words (thinFuelSource part) []))) = _
  simp only [thinFuelProgram,thinFuelPop,TM2.stepAux,thinFuelTapeRead,thinFuelGetPut,ite_true,
    List.head?_nil,List.tail_nil,Option.isSome_none,Bool.cond_false,thinFuelTapeWrite,thinFuelPutPut]
  cases thinFuelAfter part <;> rfl

private def thinFuelMove (part : ThinFuelMove) (word : List Bool) (words : ThinFuelWords) :
    ThinFuelRun (thinFuelCfg (some (.move part)) (thinFuelPut words (thinFuelSource part) word))
      (thinFuelCfg (thinFuelAfter part) (thinFuelPut
        (thinFuelPrepend (thinFuelDestination part) word.reverse words) (thinFuelSource part) [])) (word.length+1) := by
  induction word generalizing words with
  | nil =>
    rw [List.reverse_nil,thinFuelPrependEmpty _ (thinFuelMoveUnique part)]
    exact thinFuelOne (thinFuelMoveLast part words)
  | cons symbol word ih =>
    have first := thinFuelOne (thinFuelMoveOne part symbol word words)
    have all := thinFuelThen first (ih (thinFuelPrepend (thinFuelDestination part) [symbol] words))
    rw [thinFuelPrependAppend _ (thinFuelMoveUnique part)] at all
    simpa only [List.reverse_cons,List.length_cons,Nat.add_comm] using all

private theorem thinFuelInit (word : List Bool) :
    initList steinerUnaryThinLoadFuelMachine word = thinFuelCfg (some (.move .archive)) {live := word} := by
  apply congrArg (fun stk : Fin 7 → List Bool =>
    (⟨some (.move .archive),thinFuelInitial,stk⟩ : steinerUnaryThinLoadFuelMachine.Cfg))
  funext i
  simp [steinerUnaryThinLoadFuelMachine,thinFuelTapes]

private theorem thinFuelHalt (word : List Bool) :
    haltList steinerUnaryThinLoadFuelMachine word = thinFuelCfg none {answer := word} := by
  apply congrArg (fun stk : Fin 7 → List Bool =>
    (⟨none,thinFuelInitial,stk⟩ : steinerUnaryThinLoadFuelMachine.Cfg))
  funext i
  fin_cases i <;> rfl

private def thinFuelHeld (base : List Bool) : ThinFuelWords :=
  {base := base.reverse}

private noncomputable def thinFuelMounted {k : ℕ} {L R : Type} (slot : Fin k ↪ Fin 7)
    (tag : StackMachineTag Bool Bool L ThinFuelLabel R ThinFuelRegister)
    (returnTo : ThinFuelLabel) (held : ThinFuelWords) (c : Turing.TM2.Cfg (fun _ : Fin k => Bool) L R) :
    steinerUnaryThinLoadFuelMachine.Cfg :=
  StackIndexEmbedding.configuration slot (thinFuelTapes held) (tag.returningConfiguration returnTo c)

private noncomputable def thinFuelMountRun {k : ℕ} {L R : Type} (slot : Fin k ↪ Fin 7)
    (tag : StackMachineTag Bool Bool L ThinFuelLabel R ThinFuelRegister)
    (returnTo : ThinFuelLabel) (held : ThinFuelWords)
    (base : L → StackMachineTag.Program (Fin k) Bool L R)
    (code : ThinFuelLabel → StackMachineTag.Program (Fin k) Bool ThinFuelLabel ThinFuelRegister)
    (tagged : ∀ l, code (tag.writeLabel l) = tag.returningStatement returnTo (base l))
    (mounted : ∀ l, thinFuelProgram (tag.writeLabel l) = StackIndexEmbedding.statement slot (code (tag.writeLabel l)))
    {a b : Turing.TM2.Cfg (fun _ : Fin k => Bool) L R} {time : ℕ}
    (run : EvalsToInTime (TM2.step base) a (some b) time) :
    ThinFuelRun (thinFuelMounted slot tag returnTo held a) (thinFuelMounted slot tag returnTo held b) time := by
  have move {c d : Turing.TM2.Cfg (fun _ : Fin k => Bool) L R} (step : TM2.step base c = some d) :
      steinerUnaryThinLoadFuelMachine.step (thinFuelMounted slot tag returnTo held c) = some (thinFuelMounted slot tag returnTo held d) := by
    have returned := tag.step_embedded_return returnTo tagged step
    have lifted := StackIndexEmbedding.step_on slot (base := code) (thinFuelTapes held) (tag.returningConfiguration returnTo c)
    rw [returned] at lifted
    rcases c with ⟨label,register,stk⟩
    cases label with
    | none => contradiction
    | some l =>
      change some (TM2.stepAux (StackIndexEmbedding.statement slot (code (tag.writeLabel l))) _ _) = _ at lifted
      rw [← mounted l] at lifted
      exact lifted
  have trace := iterate_map_some (thinFuelMounted slot tag returnTo held) move run.steps run.evals_in_steps
  exact ⟨⟨run.steps,trace⟩,run.steps_le_m⟩

private theorem thinFuelHeldBelow (base : List Bool) (i : Fin 7) (below : i.val < 5) :
    thinFuelTapes (thinFuelHeld base) i = [] := by
  have apart (j : Fin 7) (above : 5 ≤ j.val) : i ≠ j := by
    intro same
    subst j
    omega
  simp [thinFuelTapes,thinFuelHeld,apart 5 (by decide)]

private theorem thinFuelBoundary {k : ℕ} {L R : Type} (slot : Fin k ↪ Fin 7) (below : ∀ i, (slot i).val < 5)
    (tag : StackMachineTag Bool Bool L ThinFuelLabel R ThinFuelRegister) (write : tag.writeSymbol = id)
    (returnTo label : ThinFuelLabel) (base : List Bool)
    (port : Fin k) (hostPort : ThinFuelPort) (portEq : slot port = thinFuelSlot hostPort)
    (word : List Bool) (c : Turing.TM2.Cfg (fun _ : Fin k => Bool) L R)
    (atLabel : (tag.returningConfiguration returnTo c).l = some label) (atRegister : tag.writeRegister c.var = thinFuelInitial)
    (atTapes : ∀ i, c.stk i = if i = port then word else []) :
    thinFuelMounted slot tag returnTo (thinFuelHeld base) c =
      thinFuelCfg (some label) (thinFuelPut (thinFuelHeld base) hostPort word) := by
  let held := thinFuelHeld base
  have tapes : StackIndexEmbedding.tapesAt slot c.stk (thinFuelTapes held) =
      Function.update (thinFuelTapes held) (slot port) word := by
    funext i
    by_cases used : ∃ j, slot j = i
    · obtain ⟨j,rfl⟩ := used
      rw [StackIndexEmbedding.tapesAt_image,atTapes]
      by_cases same : j = port
      · subst j; simp
      · rw [ite_eq_right same,Function.update_of_ne (slot.injective.ne same),thinFuelHeldBelow base _ (below j)]
    · have outside : ∀ j, slot j ≠ i := fun j eq => used ⟨j,eq⟩
      rw [StackIndexEmbedding.tapesAt_extra _ _ _ outside,Function.update_of_ne (outside port).symm]
  change (⟨(tag.returningConfiguration returnTo c).l,tag.writeRegister c.var,
    StackIndexEmbedding.tapesAt slot (fun i => (c.stk i).map tag.writeSymbol) (thinFuelTapes held)⟩ :
    steinerUnaryThinLoadFuelMachine.Cfg) = _
  simp only [write,List.map_id]
  rw [atLabel,atRegister,tapes,portEq,thinFuelTapeWrite]
  rfl

private def thinFuelPrepare (word : List Bool) :
    ThinFuelRun (initList steinerUnaryThinLoadFuelMachine word)
      (thinFuelCfg (some thinFuelWidthStart) {thinFuelHeld word with live := word}) (2*word.length+2) := by
  have archive := thinFuelMove .archive word {}
  have restore := thinFuelMove .restore word.reverse {base := word.reverse}
  simp only [thinFuelSource,thinFuelDestination,thinFuelAfter,thinFuelPut,thinFuelGet,thinFuelPrepend,
    List.foldl_cons,List.foldl_nil,List.append_nil,List.reverse_reverse,List.length_reverse] at archive restore
  rw [thinFuelInit]
  apply thinFuelWithin (thinFuelThen archive restore)
  omega

private noncomputable def thinFuelRunWidth (base : List Bool) {input output : List Bool} {time : ℕ}
    (run : TM2OutputsInTime ThinFuelWidth input (some output) time) :
    ThinFuelRun (thinFuelCfg (some thinFuelWidthStart) {thinFuelHeld base with live := input})
      (thinFuelCfg (some .endOperand) {thinFuelHeld base with measured := output}) time := by
  let held := thinFuelHeld base
  have below (i : Fin 3) : (thinFuelWidthSlots i).val < 5 := i.isLt.trans_le (by decide)
  have first := thinFuelBoundary thinFuelWidthSlots below thinFuelWidthTag rfl .endOperand thinFuelWidthStart
    base 0 .live rfl input (initList ThinFuelWidth input) rfl rfl (fun _ => rfl)
  have last := thinFuelBoundary thinFuelWidthSlots below thinFuelWidthTag rfl .endOperand .endOperand
    base 2 .measured rfl output (haltList ThinFuelWidth output) rfl rfl (fun _ => rfl)
  have lifted := thinFuelMountRun thinFuelWidthSlots thinFuelWidthTag .endOperand held ThinFuelWidth.m
    thinFuelWidthCode (fun _ => rfl) (fun _ => rfl) run
  rw [first,last] at lifted
  exact lifted

private theorem thinFuelEndOperandStep (words : ThinFuelWords) :
    steinerUnaryThinLoadFuelMachine.step (thinFuelCfg (some .endOperand) words) =
      some (thinFuelCfg (some (.move .feedWidth)) {words with live := false::words.live}) := by
  change some (⟨some (.move .feedWidth),thinFuelInitial,Function.update (thinFuelTapes words)
    (thinFuelSlot .live) (false::words.live)⟩ : steinerUnaryThinLoadFuelMachine.Cfg) = _
  rw [thinFuelTapeWrite]
  rfl

private theorem thinFuelBetweenStep (words : ThinFuelWords) :
    steinerUnaryThinLoadFuelMachine.step (thinFuelCfg (some .betweenOperands) words) =
      some (thinFuelCfg (some (.move .feedBase)) {words with live := false::words.live}) := by
  change some (⟨some (.move .feedBase),thinFuelInitial,Function.update (thinFuelTapes words)
    (thinFuelSlot .live) (false::words.live)⟩ : steinerUnaryThinLoadFuelMachine.Cfg) = _
  rw [thinFuelTapeWrite]
  rfl

private def thinFuelFeed (base width : List Bool) :
    ThinFuelRun (thinFuelCfg (some .endOperand) {thinFuelHeld base with measured := width})
      (thinFuelCfg (some thinFuelProductStart) {live := base++false::(width.reverse++[false])})
      (base.length+width.length+4) := by
  let held := thinFuelHeld base
  have start := thinFuelOne (thinFuelEndOperandStep {held with measured := width})
  have feedWidth := thinFuelMove .feedWidth width {held with live := [false]}
  have join := thinFuelOne (thinFuelBetweenStep {held with live := width.reverse++[false]})
  have feedBase := thinFuelMove .feedBase base.reverse {live := false::(width.reverse++[false])}
  simp only [thinFuelSource,thinFuelDestination,thinFuelAfter,thinFuelPut,thinFuelGet,thinFuelPrepend,
    thinFuelHeld,held,List.foldl_cons,List.foldl_nil,List.reverse_reverse,List.length_reverse]
    at feedWidth feedBase
  have stage := thinFuelThen (thinFuelThen (thinFuelThen start feedWidth) join) feedBase
  exact thinFuelWithin stage (by omega)

private theorem thinFuelStampStep (word : List Bool) :
    steinerUnaryThinLoadFuelMachine.step (thinFuelCfg (some .stamp) {answer := word}) =
      some (haltList steinerUnaryThinLoadFuelMachine (true::word)) := by
  rw [thinFuelHalt]
  change some (⟨none,thinFuelInitial,
    Function.update (thinFuelTapes {answer := word}) (thinFuelSlot .answer) (true::word)⟩ :
      steinerUnaryThinLoadFuelMachine.Cfg) = _
  rw [thinFuelTapeWrite]
  rfl

private noncomputable def thinFuelRunProduct {input output : List Bool} {time : ℕ}
    (run : TM2OutputsInTime ThinFuelProduct input (some output) time) :
    ThinFuelRun (thinFuelCfg (some thinFuelProductStart) {live := input})
      (haltList steinerUnaryThinLoadFuelMachine (true::output)) (time+1) := by
  have below (i : Fin 5) : (thinFuelProductSlots i).val < 5 := i.isLt
  have first := thinFuelBoundary thinFuelProductSlots below thinFuelProductTag rfl .stamp thinFuelProductStart
    [] 0 .live rfl input (initList ThinFuelProduct input) rfl rfl (fun _ => rfl)
  have last := thinFuelBoundary thinFuelProductSlots below thinFuelProductTag rfl .stamp .stamp
    [] 4 .answer rfl output (haltList ThinFuelProduct output) rfl rfl (fun _ => rfl)
  have lifted := thinFuelMountRun thinFuelProductSlots thinFuelProductTag .stamp (thinFuelHeld [])
    ThinFuelProduct.m thinFuelProductCode (fun _ => rfl) (fun _ => rfl) run
  rw [first,last] at lifted
  exact thinFuelThen lifted (thinFuelOne (thinFuelStampStep output))

private theorem thinFuelProductFrame (arcs width : ℕ) :
    encodeSteinerUnaryProductRequests [(arcs,width)] =
      encodeSteinerUnaryProductCount arcs++false::(encodeSteinerUnaryProductCount width++[false]) := by
  change (encodeSteinerUnaryProductCount arcs++false::(encodeSteinerUnaryProductCount width++[false]))++[] = _
  exact List.append_nil _

private theorem thinFuelEvalMono (p : Polynomial ℕ) : Monotone p.eval := by
  intro x y bound
  change p.eval x ≤ p.eval y
  rw [Polynomial.eval_eq_sum_range,Polynomial.eval_eq_sum_range]
  exact Finset.sum_le_sum (fun _ _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left bound _))

/-- A uniform transition bound for fuel preparation in the unary arc count. -/
noncomputable def steinerUnaryThinLoadFuelTime (size : ℕ) : ℕ :=
  steinerUnaryProductMachine_polytime.time.eval (2*size+2)+7*size+8

/-- Native computation of the exact fuel, including the empty graph's single final test. -/
noncomputable def steinerUnaryThinLoadFuelMachine_run (arcs : ℕ) :
    TM2OutputsInTime steinerUnaryThinLoadFuelMachine (encodeSteinerUnaryProductCount arcs)
      (some (encodeSteinerUnaryProductCount (steinerThinLoadFuel arcs))) (steinerUnaryThinLoadFuelTime arcs) := by
  let A := encodeSteinerUnaryProductCount arcs
  let W := encodeSteinerUnaryProductCount arcs.size
  let P := encodeSteinerUnaryProductRequests [(arcs,arcs.size)]
  let R := encodeSteinerUnaryProductCount (arcs*arcs.size)
  let p := steinerUnaryProductMachine_polytime.time
  have widthFits : arcs.size ≤ arcs := Nat.size_le.mpr Nat.lt_two_pow_self
  have widthLength : W.length = arcs.size := List.length_replicate ..
  have arcLength : A.length = arcs := List.length_replicate ..
  have command : P = A++false::(W++[false]) := thinFuelProductFrame arcs arcs.size
  have commandSize : P.length = arcs+arcs.size+2 := by
    rw [command]
    simp only [List.length_append,List.length_cons,List.length_nil,arcLength,widthLength]
    omega
  have commandFits : P.length ≤ 2*arcs+2 := by omega
  have productTime := thinFuelEvalMono p commandFits
  change p.eval P.length ≤ p.eval (2*arcs+2) at productTime
  have prepare := thinFuelPrepare A
  have measure := thinFuelRunWidth A (steinerUnaryBitWidthMachine_run arcs)
  have feed := thinFuelFeed A W
  have widthReverse : W.reverse = W := by
    simp only [W,encodeSteinerUnaryProductCount,List.reverse_replicate]
  rw [widthReverse,← command] at feed
  have product : TM2OutputsInTime ThinFuelProduct P (some R) (p.eval P.length) := by
    simpa only [steinerUnaryProductMachine_polytime,Equiv.refl,List.map_id_fun,id_eq,P,R,p,steinerUnaryProductSum,
      List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero] using
      steinerUnaryProductMachine_polytime.outputsFun [(arcs,arcs.size)]
  have untilProduct := thinFuelThen (thinFuelThen prepare measure) feed
  rw [steinerThinLoadFuel_eq_size]
  change TM2OutputsInTime steinerUnaryThinLoadFuelMachine A (some (true::R)) (steinerUnaryThinLoadFuelTime arcs)
  apply thinFuelWithin (thinFuelThen untilProduct (thinFuelRunProduct product))
  change 2*A.length+2+(3*arcs+1)+(A.length+W.length+4)+(p.eval P.length+1) ≤ p.eval (2*arcs+2)+7*arcs+8
  omega

/-- The exact natural-number fuel has one transition polynomial in unary input length. -/
noncomputable def steinerUnaryThinLoadFuelMachine_polytime :
    TM2ComputableInPolyTime encodeSteinerUnaryProductCount encodeSteinerUnaryProductCount steinerThinLoadFuel where
  tm := steinerUnaryThinLoadFuelMachine
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time := steinerUnaryProductMachine_polytime.time.comp (Polynomial.C 2*Polynomial.X+Polynomial.C 2)+
    Polynomial.C 7*Polynomial.X+Polynomial.C 8
  outputsFun arcs := by
    simpa only [Equiv.refl,List.map_id_fun,id_eq,Polynomial.eval_comp,Polynomial.eval_add,Polynomial.eval_mul,
      Polynomial.eval_C,Polynomial.eval_X,steinerUnaryThinLoadFuelTime,encodeSteinerUnaryProductCount,List.length_replicate]
      using steinerUnaryThinLoadFuelMachine_run arcs

end OnlineReachabilityPreservers
