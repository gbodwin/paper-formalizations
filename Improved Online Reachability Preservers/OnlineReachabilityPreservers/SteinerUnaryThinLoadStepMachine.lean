import OnlineReachabilityPreservers.SteinerUnaryThinLoadFuelMachine
import OnlineReachabilityPreservers.SteinerUnaryThinLoadLoopMachine

/-! Run a complete native fractional thin update with its original fuel. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

/-- The current table is updated by the exact reference fuel for the supplied arc count. -/
def steinerThinLoadStep {n : ℕ} (rows keys : List (Fin n × Fin n)) (cells : List (List Bool))
    (ceiling : List Bool) (demand : Fin n × Fin n) (supply : ℕ) : List (List Bool) × ℕ :=
  steinerThinLoadLoop rows keys cells ceiling demand supply (steinerThinLoadFuel supply)

/-- For an encoded reference state, the result is the covered thin-step state and its bounded cut count. -/
theorem steinerThinLoadStep_refines {n labels width : ℕ} (rows keys : List (Fin n × Fin n)) (demand : Fin n × Fin n)
    (reachable : Reach rows.toFinset demand.1 demand.2) (simple : rows.Nodup) (complete : ∀ e, e ∈ keys)
    (code : Fin n → List Bool) (numeric : ∀ v, binaryWordValue (code v) = v.val)
    (bounded : ∀ v, (code v).length ≤ labels) (base ceiling : List Bool)
    (size : binaryWordValue base = n) (supply : binaryWordValue ceiling = rows.toFinset.card)
    (widthFits : rows.toFinset.card.log2+1 < 2^width) (table : FinThinLoadTable n) (cells : List (List Bool))
    (encoded : EncodesThinLoadTable table cells width)
    (invariant : ∀ e ∈ rows.toFinset, table.read e ≤ rows.toFinset.card.log2+1) :
    let graph := rows.toFinset
    let out := steinerThinLoadStep rows keys cells ceiling demand graph.card
    ∃ ending : FinThinLoadTable n, EncodesThinLoadTable ending out.1 width ∧
      ending.read = thinCoverStep graph demand table.read ∧ CutCovered graph demand ending.read ∧
      out.2 ≤ graph.card*(graph.card.log2+1) ∧ (∀ e ∈ graph, ending.read e ≤ graph.card.log2+1) := by
  let graph := rows.toFinset
  let fuel := steinerThinLoadFuel graph.card
  obtain ⟨ending,encodedEnd,sameLoads,sameCount,boundedEnd⟩ := steinerThinLoadLoop_refines rows keys demand reachable
    simple complete code numeric bounded base ceiling size supply widthFits fuel table cells encoded invariant
  have covered := (thinCoverStep_spec graph graph (fun _ h => h)
    demand reachable table.read invariant).2.2.1
  have cap := thinCoverLoop_updates graph graph (fun _ h => h)
    demand reachable fuel table.read invariant
  change ending.read = thinCoverStep graph demand table.read at sameLoads
  rw [← sameLoads] at covered
  refine ⟨ending,encodedEnd,sameLoads,covered,?_,boundedEnd⟩
  change (steinerThinLoadLoop rows keys cells ceiling demand graph.card fuel).2 ≤ _
  rw [sameCount]
  exact (Nat.le_add_left ..).trans cap

private abbrev AutomaticThinSymbol := SteinerGraphSeedStartSymbol
private def automaticThinWord (bit : Bool) : AutomaticThinSymbol := steinerGraphSeedWordSymbol (some bit)
private def automaticThinTally : AutomaticThinSymbol := automaticThinWord true
private def automaticThinEnd : AutomaticThinSymbol := steinerGraphSeedWordSymbol none
private abbrev automaticThinTallies (value : ℕ) : List AutomaticThinSymbol := List.replicate value automaticThinTally
private def automaticThinKey (value : ℕ) : List AutomaticThinSymbol := automaticThinTallies value++[automaticThinEnd]

private def automaticThinBody {n : ℕ} (rows keys : List (Fin n × Fin n)) (cells : List (List Bool))
    (ceiling : List Bool) (demand : Fin n × Fin n) (supply : ℕ) : List AutomaticThinSymbol :=
  (encodeSteinerUnaryThinLoadLoop rows keys cells ceiling demand supply 0).tail

/-- The original arc count precedes the loop body. The fuel is generated in the machine. -/
def encodeSteinerUnaryThinLoadStep {n : ℕ} (rows keys : List (Fin n × Fin n)) (cells : List (List Bool))
    (ceiling : List Bool) (demand : Fin n × Fin n) (supply : ℕ) : List AutomaticThinSymbol :=
  automaticThinKey supply++automaticThinBody rows keys cells ceiling demand supply

def steinerUnaryThinLoadStepAnswer {n : ℕ} (rows keys : List (Fin n × Fin n)) (cells : List (List Bool))
    (ceiling : List Bool) (demand : Fin n × Fin n) (supply : ℕ) : List AutomaticThinSymbol :=
  steinerUnaryThinLoadLoopAnswer rows keys cells ceiling demand supply (steinerThinLoadFuel supply)

private theorem automaticThinLoopFrame {n : ℕ} (rows keys : List (Fin n × Fin n)) (cells : List (List Bool))
    (ceiling : List Bool) (demand : Fin n × Fin n) (supply fuel : ℕ) :
    encodeSteinerUnaryThinLoadLoop rows keys cells ceiling demand supply fuel =
      automaticThinKey fuel++automaticThinBody rows keys cells ceiling demand supply := by
  change (automaticThinKey fuel++_)++_ = automaticThinKey fuel++((automaticThinKey 0++_)++_).tail
  simp only [List.append_assoc]
  rfl

private theorem automaticThinCountWord (value : ℕ) :
    (encodeSteinerUnaryProductCount value).map automaticThinWord = automaticThinTallies value := by
  simp only [encodeSteinerUnaryProductCount,List.map_replicate,automaticThinTallies,automaticThinTally]

private abbrev AutomaticThinFuel := steinerUnaryThinLoadFuelMachine
private abbrev AutomaticThinLoop := steinerUnaryThinLoadLoopMachine
private instance : Fintype AutomaticThinFuel.Λ := AutomaticThinFuel.ΛFin
private instance : Fintype AutomaticThinFuel.σ := AutomaticThinFuel.σFin
private instance : Fintype AutomaticThinLoop.Λ := AutomaticThinLoop.ΛFin
private instance : Fintype AutomaticThinLoop.σ := AutomaticThinLoop.σFin

private inductive AutomaticThinMove where
  | parkBody | feedBody | feedFuel
  deriving DecidableEq

private instance : Fintype AutomaticThinMove where
  elems := {.parkBody,.feedBody,.feedFuel}
  complete := by intro part; cases part <;> simp

private inductive AutomaticThinLabel where
  | count | move (part : AutomaticThinMove) | delimiter | finish
  | fuel (label : AutomaticThinFuel.Λ) | loop (label : AutomaticThinLoop.Λ)
  deriving Fintype

private inductive AutomaticThinPort where
  | input | fuelIn | fuelOut | loopIn | answer | body
  deriving DecidableEq

private def automaticThinSlot : AutomaticThinPort → Fin 67
  | .input => 65
  | .fuelIn => 0
  | .fuelOut => 4
  | .loopIn => 5
  | .answer => 3
  | .body => 66

private abbrev AutomaticThinRegister := Option AutomaticThinSymbol × AutomaticThinFuel.σ × AutomaticThinLoop.σ
private abbrev AutomaticThinCode := StackMachineTag.Program (Fin 67) AutomaticThinSymbol AutomaticThinLabel AutomaticThinRegister

private def automaticThinInitial : AutomaticThinRegister := (none,AutomaticThinFuel.initialState,AutomaticThinLoop.initialState)
private def automaticThinNext (label : AutomaticThinLabel) : AutomaticThinCode := load (fun _ => automaticThinInitial) (goto fun _ => label)
private def automaticThinStop : AutomaticThinCode := load (fun _ => automaticThinInitial) halt
private def automaticThinPop (port : AutomaticThinPort) (rest : AutomaticThinCode) : AutomaticThinCode :=
  pop (automaticThinSlot port) (fun _ s => (s,AutomaticThinFuel.initialState,AutomaticThinLoop.initialState)) rest
private def automaticThinKeep (ports : List AutomaticThinPort) (rest : AutomaticThinCode) : AutomaticThinCode :=
  ports.foldr (fun port code => push (automaticThinSlot port) (fun r => r.1.getD automaticThinEnd) code) rest

private def automaticThinFuelStart : AutomaticThinLabel := .fuel AutomaticThinFuel.main
private def automaticThinLoopStart : AutomaticThinLabel := .loop AutomaticThinLoop.main

private def automaticThinSource : AutomaticThinMove → AutomaticThinPort
  | .parkBody => .input
  | .feedBody => .body
  | .feedFuel => .fuelOut

private def automaticThinDestination : AutomaticThinMove → List AutomaticThinPort
  | .parkBody => [.body]
  | .feedBody | .feedFuel => [.loopIn]

private def automaticThinAfter : AutomaticThinMove → Option AutomaticThinLabel
  | .parkBody => some automaticThinFuelStart
  | .feedBody => some .delimiter
  | .feedFuel => some automaticThinLoopStart

private def automaticThinReadWord : AutomaticThinSymbol → Option Bool
  | Sum.inr (Sum.inr (Sum.inr (some bit))) => some bit
  | _ => none

private def automaticThinFuelTag :
    StackMachineTag Bool AutomaticThinSymbol AutomaticThinFuel.Λ AutomaticThinLabel
      AutomaticThinFuel.σ AutomaticThinRegister where
  writeSymbol := automaticThinWord
  readSymbol := automaticThinReadWord
  writeRegister r := (none,r,AutomaticThinLoop.initialState)
  readRegister r := r.2.1
  writeLabel := .fuel
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def automaticThinLoopTag :
    StackMachineTag AutomaticThinSymbol AutomaticThinSymbol AutomaticThinLoop.Λ AutomaticThinLabel
      AutomaticThinLoop.σ AutomaticThinRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister r := (none,AutomaticThinFuel.initialState,r)
  readRegister r := r.2.2
  writeLabel := .loop
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def automaticThinSlots {k : ℕ} (fits : k ≤ 67) : Fin k ↪ Fin 67 where
  toFun i := ⟨i.val,i.isLt.trans_le fits⟩
  inj' := fun _ _ same => Fin.ext (congrArg (Fin.val : Fin 67 → ℕ) same)

private def automaticThinFuelSlots : Fin 7 ↪ Fin 67 := automaticThinSlots (by decide)
private def automaticThinLoopSlots : Fin 65 ↪ Fin 67 := automaticThinSlots (by decide)

private def automaticThinFuelCode : AutomaticThinLabel → StackMachineTag.Program
    (Fin 7) AutomaticThinSymbol AutomaticThinLabel AutomaticThinRegister
  | .fuel label => automaticThinFuelTag.returningStatement (.move .feedBody) (AutomaticThinFuel.m label)
  | _ => halt

private def automaticThinLoopCode : AutomaticThinLabel → StackMachineTag.Program
    (Fin 65) AutomaticThinSymbol AutomaticThinLabel AutomaticThinRegister
  | .loop label => automaticThinLoopTag.returningStatement .finish (AutomaticThinLoop.m label)
  | _ => halt

private def automaticThinProgram : AutomaticThinLabel → AutomaticThinCode
  | .count => automaticThinPop .input <|
      branch (fun r => r.1.isSome)
        (branch (fun r => decide (r.1 = some automaticThinEnd)) (automaticThinNext (.move .parkBody))
          (automaticThinKeep [.fuelIn] (automaticThinNext .count)))
        automaticThinStop
  | .move part => automaticThinPop (automaticThinSource part) <|
      branch (fun r => r.1.isSome) (automaticThinKeep (automaticThinDestination part) (automaticThinNext (.move part)))
        ((automaticThinAfter part).elim automaticThinStop automaticThinNext)
  | .delimiter => push (automaticThinSlot .loopIn) (fun _ => automaticThinEnd) (automaticThinNext (.move .feedFuel))
  | .finish => automaticThinStop
  | .fuel label => StackIndexEmbedding.statement automaticThinFuelSlots (automaticThinFuelCode (.fuel label))
  | .loop label => StackIndexEmbedding.statement automaticThinLoopSlots (automaticThinLoopCode (.loop label))

/-- Compute the exact fuel, then run the native original-graph thin load loop. -/
abbrev steinerUnaryThinLoadStepMachine : FinTM2 where
  K := Fin 67
  k₀ := 65
  k₁ := 3
  Γ _ := AutomaticThinSymbol
  Λ := AutomaticThinLabel
  main := .count
  σ := AutomaticThinRegister
  initialState := automaticThinInitial
  m := automaticThinProgram

@[ext]
private structure AutomaticThinWords where
  input : List AutomaticThinSymbol := []
  fuelIn : List AutomaticThinSymbol := []
  fuelOut : List AutomaticThinSymbol := []
  loopIn : List AutomaticThinSymbol := []
  answer : List AutomaticThinSymbol := []
  body : List AutomaticThinSymbol := []

private def automaticThinGet (words : AutomaticThinWords) : AutomaticThinPort → List AutomaticThinSymbol
  | .input => words.input
  | .fuelIn => words.fuelIn
  | .fuelOut => words.fuelOut
  | .loopIn => words.loopIn
  | .answer => words.answer
  | .body => words.body

private def automaticThinPut (words : AutomaticThinWords) (port : AutomaticThinPort)
    (word : List AutomaticThinSymbol) : AutomaticThinWords :=
  match port with
  | .input => {words with input := word}
  | .fuelIn => {words with fuelIn := word}
  | .fuelOut => {words with fuelOut := word}
  | .loopIn => {words with loopIn := word}
  | .answer => {words with answer := word}
  | .body => {words with body := word}

private def automaticThinTapes (words : AutomaticThinWords) (i : Fin 67) : List AutomaticThinSymbol :=
  if i = 65 then words.input else if i = 0 then words.fuelIn else if i = 4 then words.fuelOut
  else if i = 5 then words.loopIn else if i = 3 then words.answer else if i = 66 then words.body else []

private def automaticThinCfg (label : Option AutomaticThinLabel) (words : AutomaticThinWords) : steinerUnaryThinLoadStepMachine.Cfg :=
  ⟨label,automaticThinInitial,automaticThinTapes words⟩

private abbrev AutomaticThinRun (a b : steinerUnaryThinLoadStepMachine.Cfg) (time : ℕ) :=
  EvalsToInTime steinerUnaryThinLoadStepMachine.step a (some b) time

private def automaticThinOne {a b : steinerUnaryThinLoadStepMachine.Cfg}
    (step : steinerUnaryThinLoadStepMachine.step a = some b) : AutomaticThinRun a b 1 :=
  ⟨⟨1,step⟩,le_rfl⟩

private def automaticThinThen {a b c : steinerUnaryThinLoadStepMachine.Cfg} {x y : ℕ}
    (first : AutomaticThinRun a b x) (second : AutomaticThinRun b c y) : AutomaticThinRun a c (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ first second

private def automaticThinWithin {a b : steinerUnaryThinLoadStepMachine.Cfg} {x y : ℕ}
    (run : AutomaticThinRun a b x) (fits : x ≤ y) : AutomaticThinRun a b y := ⟨run.toEvalsTo,run.steps_le_m.trans fits⟩

private theorem automaticThinTapeRead (words : AutomaticThinWords) (port : AutomaticThinPort) :
    automaticThinTapes words (automaticThinSlot port) = automaticThinGet words port := by
  cases port <;> rfl

private theorem automaticThinTapeWrite (words : AutomaticThinWords) (port : AutomaticThinPort) (data : List AutomaticThinSymbol) :
    Function.update (automaticThinTapes words) (automaticThinSlot port) data =
      automaticThinTapes (automaticThinPut words port data) := by
  cases port <;> funext i <;> fin_cases i <;> rfl

private theorem automaticThinGetPut (words : AutomaticThinWords) (port read : AutomaticThinPort) (data : List AutomaticThinSymbol) :
    automaticThinGet (automaticThinPut words port data) read = if read = port then data else automaticThinGet words read := by
  cases port <;> cases read <;> rfl

private theorem automaticThinPutPut (words : AutomaticThinWords) (port : AutomaticThinPort)
    (first second : List AutomaticThinSymbol) :
    automaticThinPut (automaticThinPut words port first) port second = automaticThinPut words port second := by
  cases port <;> rfl

private theorem automaticThinWordsEq {a b : AutomaticThinWords} (equal : ∀ port, automaticThinGet a port = automaticThinGet b port) :
    a = b :=
  AutomaticThinWords.ext
    (equal .input) (equal .fuelIn) (equal .fuelOut) (equal .loopIn) (equal .answer) (equal .body)

private def automaticThinPrepend (ports : List AutomaticThinPort) (data : List AutomaticThinSymbol)
    (words : AutomaticThinWords) : AutomaticThinWords :=
  ports.foldl (fun ws port => automaticThinPut ws port (data++automaticThinGet ws port)) words

private theorem automaticThinPrependRead (ports : List AutomaticThinPort) (unique : ports.Nodup)
    (data : List AutomaticThinSymbol) (words : AutomaticThinWords) (port : AutomaticThinPort) :
    automaticThinGet (automaticThinPrepend ports data words) port =
      if port ∈ ports then data++automaticThinGet words port else automaticThinGet words port := by
  induction ports generalizing words with
  | nil => simp [automaticThinPrepend]
  | cons first rest ih =>
    let next := automaticThinPut words first (data++automaticThinGet words first)
    have separate := List.nodup_cons.mp unique
    change automaticThinGet (automaticThinPrepend rest data next) port =
      if port ∈ first::rest then data++automaticThinGet words port else automaticThinGet words port
    rw [ih separate.2,automaticThinGetPut]
    by_cases same : port = first
    · subst port; simp [separate.1]
    · simp [same,List.mem_cons]

private theorem automaticThinPrependEmpty (ports : List AutomaticThinPort) (unique : ports.Nodup) (words : AutomaticThinWords) :
    automaticThinPrepend ports [] words = words := by
  apply automaticThinWordsEq
  intro port
  simp only [automaticThinPrependRead ports unique,List.nil_append,ite_self]

private theorem automaticThinPrependAppend (ports : List AutomaticThinPort) (unique : ports.Nodup)
    (first second : List AutomaticThinSymbol) (words : AutomaticThinWords) :
    automaticThinPrepend ports first (automaticThinPrepend ports second words) = automaticThinPrepend ports (first++second) words := by
  apply automaticThinWordsEq
  intro port
  by_cases present : port ∈ ports <;> simp [automaticThinPrependRead ports unique,present,List.append_assoc]

private theorem automaticThinPrependWrite (ports : List AutomaticThinPort) (unique : ports.Nodup)
    (part : AutomaticThinPort) (apart : part ∉ ports) (prefixWord data : List AutomaticThinSymbol) (words : AutomaticThinWords) :
    automaticThinPrepend ports prefixWord (automaticThinPut words part data) =
      automaticThinPut (automaticThinPrepend ports prefixWord words) part data := by
  apply automaticThinWordsEq
  intro port
  by_cases same : port = part
  · subst port
    simp [automaticThinPrependRead ports unique,automaticThinGetPut,apart]
  · simp [automaticThinPrependRead ports unique,automaticThinGetPut,same]

private theorem automaticThinKeepStepAux (ports : List AutomaticThinPort) (symbol : AutomaticThinSymbol)
    (rest : AutomaticThinCode) (words : AutomaticThinWords) :
    TM2.stepAux (automaticThinKeep ports rest)
        (some symbol,AutomaticThinFuel.initialState,AutomaticThinLoop.initialState)
        (automaticThinTapes words) =
      TM2.stepAux rest
        (some symbol,AutomaticThinFuel.initialState,AutomaticThinLoop.initialState)
        (automaticThinTapes (automaticThinPrepend ports [symbol] words)) := by
  induction ports generalizing words with
  | nil => rfl
  | cons port ports ih =>
    change TM2.stepAux (automaticThinKeep ports rest) _ (Function.update (automaticThinTapes words) (automaticThinSlot port)
        (symbol::automaticThinTapes words (automaticThinSlot port))) = _
    rw [automaticThinTapeRead,automaticThinTapeWrite]
    exact ih _

private theorem automaticThinMoveUnique (part : AutomaticThinMove) : (automaticThinDestination part).Nodup := by
  cases part <;> decide +revert

private theorem automaticThinMoveApart (part : AutomaticThinMove) : automaticThinSource part ∉ automaticThinDestination part := by
  cases part <;> decide +revert

private theorem automaticThinMoveOne (part : AutomaticThinMove) (symbol : AutomaticThinSymbol) (tail : List AutomaticThinSymbol)
    (words : AutomaticThinWords) :
    steinerUnaryThinLoadStepMachine.step
      (automaticThinCfg (some (.move part)) (automaticThinPut words (automaticThinSource part) (symbol::tail))) =
      some (automaticThinCfg (some (.move part))
        (automaticThinPut (automaticThinPrepend (automaticThinDestination part) [symbol] words) (automaticThinSource part) tail)) := by
  change some (TM2.stepAux (automaticThinProgram (.move part)) automaticThinInitial
    (automaticThinTapes (automaticThinPut words (automaticThinSource part) (symbol::tail)))) = _
  simp only [automaticThinProgram,automaticThinPop,TM2.stepAux,automaticThinTapeRead,automaticThinGetPut,ite_true,
    List.head?_cons,List.tail_cons,Option.isSome_some,Bool.cond_true,automaticThinTapeWrite,automaticThinPutPut]
  rw [automaticThinKeepStepAux,automaticThinPrependWrite _ (automaticThinMoveUnique part) _ (automaticThinMoveApart part)]
  rfl

private theorem automaticThinMoveLast (part : AutomaticThinMove) (words : AutomaticThinWords) :
    steinerUnaryThinLoadStepMachine.step
      (automaticThinCfg (some (.move part)) (automaticThinPut words (automaticThinSource part) [])) =
      some (automaticThinCfg (automaticThinAfter part) (automaticThinPut words (automaticThinSource part) [])) := by
  change some (TM2.stepAux (automaticThinProgram (.move part)) automaticThinInitial
    (automaticThinTapes (automaticThinPut words (automaticThinSource part) []))) = _
  simp only [automaticThinProgram,automaticThinPop,TM2.stepAux,automaticThinTapeRead,automaticThinGetPut,ite_true,
    List.head?_nil,List.tail_nil,Option.isSome_none,Bool.cond_false,automaticThinTapeWrite,automaticThinPutPut]
  cases automaticThinAfter part <;> rfl

private def automaticThinMove (part : AutomaticThinMove) (word : List AutomaticThinSymbol) (words : AutomaticThinWords) :
    AutomaticThinRun (automaticThinCfg (some (.move part)) (automaticThinPut words (automaticThinSource part) word))
      (automaticThinCfg (automaticThinAfter part) (automaticThinPut
        (automaticThinPrepend (automaticThinDestination part) word.reverse words) (automaticThinSource part) [])) (word.length+1) := by
  induction word generalizing words with
  | nil =>
    rw [List.reverse_nil,automaticThinPrependEmpty _ (automaticThinMoveUnique part)]
    exact automaticThinOne (automaticThinMoveLast part words)
  | cons symbol word ih =>
    have first := automaticThinOne (automaticThinMoveOne part symbol word words)
    have all := automaticThinThen first (ih (automaticThinPrepend (automaticThinDestination part) [symbol] words))
    rw [automaticThinPrependAppend _ (automaticThinMoveUnique part)] at all
    simpa only [List.reverse_cons,List.length_cons,Nat.add_comm] using all

private theorem automaticThinInit (word : List AutomaticThinSymbol) :
    initList steinerUnaryThinLoadStepMachine word = automaticThinCfg (some .count) {input := word} := by
  apply congrArg (fun stk : Fin 67 → List AutomaticThinSymbol =>
    (⟨some .count,automaticThinInitial,stk⟩ : steinerUnaryThinLoadStepMachine.Cfg))
  funext i
  fin_cases i <;> rfl

private theorem automaticThinHalt (word : List AutomaticThinSymbol) :
    haltList steinerUnaryThinLoadStepMachine word = automaticThinCfg none {answer := word} := by
  apply congrArg (fun stk : Fin 67 → List AutomaticThinSymbol =>
    (⟨none,automaticThinInitial,stk⟩ : steinerUnaryThinLoadStepMachine.Cfg))
  funext i
  fin_cases i <;> rfl

private theorem automaticThinReadTally (tail : List AutomaticThinSymbol) (saved : ℕ) :
    steinerUnaryThinLoadStepMachine.step (automaticThinCfg (some .count)
        {input := automaticThinTally::tail,fuelIn := automaticThinTallies saved}) =
      some (automaticThinCfg (some .count) {input := tail,fuelIn := automaticThinTallies (saved+1)}) := by
  let words : AutomaticThinWords := {input := automaticThinTally::tail,fuelIn := automaticThinTallies saved}
  let updated := Function.update (automaticThinTapes words) (automaticThinSlot .input) tail
  change some (⟨some .count,automaticThinInitial,Function.update updated (automaticThinSlot .fuelIn)
    (automaticThinTally::updated (automaticThinSlot .fuelIn))⟩ : steinerUnaryThinLoadStepMachine.Cfg) = _
  dsimp only [updated]
  rw [automaticThinTapeWrite,automaticThinTapeRead,automaticThinTapeWrite]
  rfl

private theorem automaticThinReadEnd (body : List AutomaticThinSymbol) (saved : ℕ) :
    steinerUnaryThinLoadStepMachine.step (automaticThinCfg (some .count)
        {input := automaticThinEnd::body,fuelIn := automaticThinTallies saved}) =
      some (automaticThinCfg (some (.move .parkBody)) {input := body,fuelIn := automaticThinTallies saved}) := by
  let words : AutomaticThinWords := {input := automaticThinEnd::body,fuelIn := automaticThinTallies saved}
  change some (⟨some (.move .parkBody),automaticThinInitial,Function.update
    (automaticThinTapes words) (automaticThinSlot .input) body⟩ : steinerUnaryThinLoadStepMachine.Cfg) = _
  rw [automaticThinTapeWrite]
  rfl

private def automaticThinScanCount (count saved : ℕ) (body : List AutomaticThinSymbol) :
    AutomaticThinRun (automaticThinCfg (some .count)
        {input := automaticThinTallies count++automaticThinEnd::body,fuelIn := automaticThinTallies saved})
      (automaticThinCfg (some (.move .parkBody)) {input := body,fuelIn := automaticThinTallies (count+saved)})
      (count+1) := by
  induction count generalizing saved with
  | zero =>
    simpa only [Nat.zero_add,automaticThinTallies,List.replicate_zero,List.nil_append] using
      automaticThinOne (automaticThinReadEnd body saved)
  | succ count ih =>
    have first := automaticThinOne (automaticThinReadTally (automaticThinTallies count++automaticThinEnd::body) saved)
    have rest := ih (saved+1)
    have sum : count+(saved+1) = count+1+saved := by omega
    rw [sum] at rest
    simp only [automaticThinTallies,List.replicate_succ,List.cons_append]
    apply automaticThinWithin (automaticThinThen first rest)
    omega

private def automaticThinHeld (body : List AutomaticThinSymbol) : AutomaticThinWords := {body := body.reverse}

private def automaticThinPrepare (arcs : ℕ) (body : List AutomaticThinSymbol) :
    AutomaticThinRun (initList steinerUnaryThinLoadStepMachine (automaticThinKey arcs++body))
      (automaticThinCfg (some automaticThinFuelStart) {automaticThinHeld body with fuelIn := automaticThinTallies arcs})
      (arcs+body.length+2) := by
  have count := automaticThinScanCount arcs 0 body
  have save := automaticThinMove .parkBody body {fuelIn := automaticThinTallies arcs}
  simp only [automaticThinTallies,List.replicate_zero,Nat.add_zero] at count
  simp only [automaticThinSource,automaticThinDestination,automaticThinAfter,automaticThinPut,automaticThinGet,
    automaticThinPrepend,List.foldl_cons,List.foldl_nil,List.append_nil] at save
  rw [automaticThinInit]
  simp only [automaticThinKey,List.append_assoc,List.singleton_append]
  apply automaticThinWithin (automaticThinThen count save)
  omega

private theorem automaticThinDelimiterStep (words : AutomaticThinWords) :
    steinerUnaryThinLoadStepMachine.step (automaticThinCfg (some .delimiter) words) =
      some (automaticThinCfg (some (.move .feedFuel)) {words with loopIn := automaticThinEnd::words.loopIn}) := by
  change some (⟨some (.move .feedFuel),automaticThinInitial,Function.update (automaticThinTapes words)
    (automaticThinSlot .loopIn) (automaticThinEnd::words.loopIn)⟩ : steinerUnaryThinLoadStepMachine.Cfg) = _
  rw [automaticThinTapeWrite]
  rfl

private def automaticThinFeed (word body : List AutomaticThinSymbol) :
    AutomaticThinRun (automaticThinCfg (some (.move .feedBody)) {automaticThinHeld body with fuelOut := word})
      (automaticThinCfg (some automaticThinLoopStart) {loopIn := word.reverse++automaticThinEnd::body})
      (word.length+body.length+3) := by
  have feedBody := automaticThinMove .feedBody body.reverse {fuelOut := word}
  have mark := automaticThinOne (automaticThinDelimiterStep {fuelOut := word,loopIn := body})
  have feedFuel := automaticThinMove .feedFuel word {loopIn := automaticThinEnd::body}
  simp only [automaticThinSource,automaticThinDestination,automaticThinAfter,automaticThinPut,automaticThinGet,
    automaticThinPrepend,List.foldl_cons,List.foldl_nil,List.append_nil,List.reverse_reverse,List.length_reverse]
    at feedBody feedFuel
  apply automaticThinWithin (automaticThinThen (automaticThinThen feedBody mark) feedFuel)
  omega

private noncomputable def automaticThinMounted {k : ℕ} {A L R : Type} (slot : Fin k ↪ Fin 67)
    (tag : StackMachineTag A AutomaticThinSymbol L AutomaticThinLabel R AutomaticThinRegister)
    (returnTo : AutomaticThinLabel) (held : AutomaticThinWords) (c : Turing.TM2.Cfg (fun _ : Fin k => A) L R) :
    steinerUnaryThinLoadStepMachine.Cfg :=
  StackIndexEmbedding.configuration slot (automaticThinTapes held) (tag.returningConfiguration returnTo c)

private noncomputable def automaticThinMountRun {k : ℕ} {A L R : Type} (slot : Fin k ↪ Fin 67)
    (tag : StackMachineTag A AutomaticThinSymbol L AutomaticThinLabel R AutomaticThinRegister)
    (returnTo : AutomaticThinLabel) (held : AutomaticThinWords)
    (base : L → StackMachineTag.Program (Fin k) A L R)
    (code : AutomaticThinLabel → StackMachineTag.Program (Fin k) AutomaticThinSymbol AutomaticThinLabel AutomaticThinRegister)
    (tagged : ∀ l, code (tag.writeLabel l) = tag.returningStatement returnTo (base l))
    (mounted : ∀ l, automaticThinProgram (tag.writeLabel l) = StackIndexEmbedding.statement slot (code (tag.writeLabel l)))
    {a b : Turing.TM2.Cfg (fun _ : Fin k => A) L R} {time : ℕ}
    (run : EvalsToInTime (TM2.step base) a (some b) time) :
    AutomaticThinRun (automaticThinMounted slot tag returnTo held a) (automaticThinMounted slot tag returnTo held b) time := by
  have move {c d : Turing.TM2.Cfg (fun _ : Fin k => A) L R} (step : TM2.step base c = some d) :
      steinerUnaryThinLoadStepMachine.step (automaticThinMounted slot tag returnTo held c) =
        some (automaticThinMounted slot tag returnTo held d) := by
    have returned := tag.step_embedded_return returnTo tagged step
    have lifted := StackIndexEmbedding.step_on slot (base := code) (automaticThinTapes held) (tag.returningConfiguration returnTo c)
    rw [returned] at lifted
    rcases c with ⟨label,register,stk⟩
    cases label with
    | none => contradiction
    | some l =>
      change some (TM2.stepAux (StackIndexEmbedding.statement slot (code (tag.writeLabel l))) _ _) = _ at lifted
      rw [← mounted l] at lifted
      exact lifted
  have trace := iterate_map_some (automaticThinMounted slot tag returnTo held) move run.steps run.evals_in_steps
  exact ⟨⟨run.steps,trace⟩,run.steps_le_m⟩

private theorem automaticThinHeldBelow (body : List AutomaticThinSymbol) (i : Fin 67) (below : i.val < 65) :
    automaticThinTapes (automaticThinHeld body) i = [] := by
  have apart (j : Fin 67) (above : 65 ≤ j.val) : i ≠ j := by
    intro same
    subst j
    omega
  simp [automaticThinTapes,automaticThinHeld,apart 66 (by decide)]

private theorem automaticThinBoundary {k : ℕ} {A L R : Type} (slot : Fin k ↪ Fin 67) (below : ∀ i, (slot i).val < 65)
    (tag : StackMachineTag A AutomaticThinSymbol L AutomaticThinLabel R AutomaticThinRegister)
    (returnTo label : AutomaticThinLabel) (body : List AutomaticThinSymbol)
    (port : Fin k) (hostPort : AutomaticThinPort) (portEq : slot port = automaticThinSlot hostPort)
    (word : List A) (c : Turing.TM2.Cfg (fun _ : Fin k => A) L R)
    (atLabel : (tag.returningConfiguration returnTo c).l = some label)
    (atRegister : tag.writeRegister c.var = automaticThinInitial)
    (atTapes : ∀ i, c.stk i = if i = port then word else []) :
    let held := automaticThinHeld body
    automaticThinMounted slot tag returnTo held c =
      automaticThinCfg (some label) (automaticThinPut held hostPort (word.map tag.writeSymbol)) := by
  intro held
  have tapes : StackIndexEmbedding.tapesAt slot (fun i => (c.stk i).map tag.writeSymbol) (automaticThinTapes held) =
      Function.update (automaticThinTapes held) (slot port) (word.map tag.writeSymbol) := by
    funext i
    by_cases used : ∃ j, slot j = i
    · obtain ⟨j,rfl⟩ := used
      rw [StackIndexEmbedding.tapesAt_image,atTapes]
      by_cases same : j = port
      · subst j; simp
      · rw [ite_eq_right same,Function.update_of_ne (slot.injective.ne same),automaticThinHeldBelow body _ (below j)]
        rfl
    · have outside : ∀ j, slot j ≠ i := fun j eq => used ⟨j,eq⟩
      rw [StackIndexEmbedding.tapesAt_extra _ _ _ outside,Function.update_of_ne (outside port).symm]
  change (⟨(tag.returningConfiguration returnTo c).l,tag.writeRegister c.var,
    StackIndexEmbedding.tapesAt slot (fun i => (c.stk i).map tag.writeSymbol) (automaticThinTapes held)⟩ :
    steinerUnaryThinLoadStepMachine.Cfg) = _
  rw [atLabel,atRegister,tapes,portEq,automaticThinTapeWrite]
  rfl

private noncomputable def automaticThinRunFuel (body : List AutomaticThinSymbol) {input output : List Bool} {time : ℕ}
    (run : TM2OutputsInTime AutomaticThinFuel input (some output) time) :
    AutomaticThinRun (automaticThinCfg (some automaticThinFuelStart) {automaticThinHeld body with fuelIn := input.map automaticThinWord})
      (automaticThinCfg (some (.move .feedBody)) {automaticThinHeld body with fuelOut := output.map automaticThinWord}) time := by
  let returnTo : AutomaticThinLabel := .move .feedBody
  let held := automaticThinHeld body
  have below (i : Fin 7) : (automaticThinFuelSlots i).val < 65 := i.isLt.trans_le (by decide)
  have first := automaticThinBoundary automaticThinFuelSlots below automaticThinFuelTag returnTo automaticThinFuelStart
    body 0 .fuelIn rfl input (initList AutomaticThinFuel input) rfl rfl (fun _ => rfl)
  have last := automaticThinBoundary automaticThinFuelSlots below automaticThinFuelTag returnTo returnTo
    body 4 .fuelOut rfl output (haltList AutomaticThinFuel output) rfl rfl (fun _ => rfl)
  have lifted := automaticThinMountRun automaticThinFuelSlots automaticThinFuelTag returnTo held AutomaticThinFuel.m
    automaticThinFuelCode (fun _ => rfl) (fun _ => rfl) run
  rw [first,last] at lifted
  exact lifted

private noncomputable def automaticThinRunLoop {input output : List AutomaticThinSymbol} {time : ℕ}
    (run : TM2OutputsInTime AutomaticThinLoop input (some output) time) :
    AutomaticThinRun (automaticThinCfg (some automaticThinLoopStart) {loopIn := input})
      (haltList steinerUnaryThinLoadStepMachine output) (time+1) := by
  have below (i : Fin 65) : (automaticThinLoopSlots i).val < 65 := i.isLt
  have first := automaticThinBoundary automaticThinLoopSlots below automaticThinLoopTag .finish automaticThinLoopStart
    [] 5 .loopIn rfl input (initList AutomaticThinLoop input) rfl rfl (fun _ => rfl)
  have last := automaticThinBoundary automaticThinLoopSlots below automaticThinLoopTag .finish .finish
    [] 3 .answer rfl output (haltList AutomaticThinLoop output) rfl rfl (fun _ => rfl)
  have lifted := automaticThinMountRun automaticThinLoopSlots automaticThinLoopTag .finish (automaticThinHeld []) AutomaticThinLoop.m
    automaticThinLoopCode (fun _ => rfl) (fun _ => rfl) run
  rw [first,last] at lifted
  simp only [automaticThinLoopTag,List.map_id] at lifted
  rw [automaticThinHalt]
  exact automaticThinThen lifted (automaticThinOne rfl)

private theorem automaticThinEvalMono (p : Polynomial ℕ) : Monotone p.eval := by
  intro x y bound
  change p.eval x ≤ p.eval y
  rw [Polynomial.eval_eq_sum_range,Polynomial.eval_eq_sum_range]
  exact Finset.sum_le_sum (fun _ _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left bound _))

/-- The internally generated fuel adds at most a quadratic number of symbols. -/
noncomputable def steinerUnaryThinLoadStepTime (size : ℕ) : ℕ :=
  steinerUnaryThinLoadFuelMachine_polytime.time.eval size+
    steinerUnaryThinLoadLoopMachine_polytime.time.eval (size*size+size+2)+size*size+2*size+7

/-- Compute and apply a complete fractional thin update within one uniform transition bound. -/
noncomputable def steinerUnaryThinLoadStepMachine_run {n : ℕ} (rows keys : List (Fin n × Fin n))
    (cells : List (List Bool)) (ceiling : List Bool) (demand : Fin n × Fin n) (supply : ℕ) :
    let input := encodeSteinerUnaryThinLoadStep rows keys cells ceiling demand supply
    TM2OutputsInTime steinerUnaryThinLoadStepMachine input (some (steinerUnaryThinLoadStepAnswer rows keys cells ceiling demand supply))
      (steinerUnaryThinLoadStepTime input.length) := by
  let I := encodeSteinerUnaryThinLoadStep rows keys cells ceiling demand supply
  let X := I.length
  let R := automaticThinBody rows keys cells ceiling demand supply
  let A := encodeSteinerUnaryProductCount supply
  let fuel := steinerThinLoadFuel supply
  let F := encodeSteinerUnaryProductCount fuel
  let W := automaticThinTallies fuel
  let C := encodeSteinerUnaryThinLoadLoop rows keys cells ceiling demand supply fuel
  let O := steinerUnaryThinLoadStepAnswer rows keys cells ceiling demand supply
  let p := steinerUnaryThinLoadFuelMachine_polytime.time
  let q := steinerUnaryThinLoadLoopMachine_polytime.time
  have inputSize : X = supply+1+R.length := by
    change ((automaticThinTallies supply++[automaticThinEnd])++R).length = _
    simp only [List.length_append,List.length_cons,List.length_nil,automaticThinTallies,List.length_replicate]
  have arcsFit : supply ≤ X := by omega
  have arcSize : A.length = supply := List.length_replicate ..
  have wordSize : W.length = fuel := List.length_replicate ..
  have fuelFits : fuel ≤ X*X+1 :=
    (steinerThinLoadFuel_le supply).trans (Nat.add_le_add_right (Nat.mul_le_mul arcsFit arcsFit) 1)
  have command := automaticThinLoopFrame rows keys cells ceiling demand supply fuel
  change C = automaticThinKey fuel++R at command
  have commandSize : C.length = fuel+1+R.length := by
    rw [command]
    simp only [automaticThinKey,List.length_append,List.length_cons,List.length_nil,automaticThinTallies,List.length_replicate]
  have commandFits : C.length ≤ X*X+X+2 := by omega
  have fuelTime := automaticThinEvalMono p (show A.length ≤ X by omega)
  have loopTime := automaticThinEvalMono q commandFits
  change p.eval A.length ≤ p.eval X at fuelTime
  change q.eval C.length ≤ q.eval (X*X+X+2) at loopTime
  have start := automaticThinPrepare supply R
  have formFuel := steinerUnaryThinLoadFuelMachine_polytime.outputsFun supply
  change TM2OutputsInTime AutomaticThinFuel (A.map id) (some (F.map id)) (p.eval A.length) at formFuel
  simp only [List.map_id] at formFuel
  have makeFuel := automaticThinRunFuel R formFuel
  rw [automaticThinCountWord supply,automaticThinCountWord fuel] at makeFuel
  have feed := automaticThinFeed W R
  have wordReverse : W.reverse = W := by simp only [W,automaticThinTallies,List.reverse_replicate]
  have feedShape : C = W++automaticThinEnd::R := by
    rw [command]
    simp only [automaticThinKey,W,List.append_assoc,List.singleton_append]
  rw [wordReverse,← feedShape] at feed
  have process := steinerUnaryThinLoadLoopMachine_polytime.outputsFun ⟨n,rows,keys,cells,ceiling,demand,supply,fuel⟩
  change TM2OutputsInTime AutomaticThinLoop (C.map id) (some (O.map id)) (q.eval C.length) at process
  simp only [List.map_id] at process
  have run := automaticThinThen (automaticThinThen start makeFuel) (automaticThinThen feed (automaticThinRunLoop process))
  change TM2OutputsInTime steinerUnaryThinLoadStepMachine I (some O) (steinerUnaryThinLoadStepTime X)
  apply automaticThinWithin run
  change supply+R.length+2+p.eval A.length+(W.length+R.length+3+(q.eval C.length+1)) ≤
    p.eval X+q.eval (X*X+X+2)+X*X+2*X+7
  omega

/-- The original-graph fractional update is polynomial in its supplied frame. -/
noncomputable def steinerUnaryThinLoadStepMachine_polytime :
    TM2ComputableInPolyTime
      (fun input : Σ n : ℕ, List (Fin n × Fin n) × List (Fin n × Fin n) × List (List Bool) × List Bool × (Fin n × Fin n) × ℕ =>
        match input with
        | ⟨_,rows,keys,cells,ceiling,demand,supply⟩ => encodeSteinerUnaryThinLoadStep rows keys cells ceiling demand supply)
      id (fun input => match input with
        | ⟨_,rows,keys,cells,ceiling,demand,supply⟩ => steinerUnaryThinLoadStepAnswer rows keys cells ceiling demand supply) where
  tm := steinerUnaryThinLoadStepMachine
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time :=
    let limit := (Polynomial.X : Polynomial ℕ)*Polynomial.X+Polynomial.X+Polynomial.C 2
    steinerUnaryThinLoadFuelMachine_polytime.time+steinerUnaryThinLoadLoopMachine_polytime.time.comp limit+
      Polynomial.X*Polynomial.X+Polynomial.C 2*Polynomial.X+Polynomial.C 7
  outputsFun input := by
    rcases input with ⟨n,rows,keys,cells,ceiling,demand,supply⟩
    simpa only [Equiv.refl,List.map_id_fun,id_eq,Polynomial.eval_comp,Polynomial.eval_add,Polynomial.eval_mul,
      Polynomial.eval_C,Polynomial.eval_X,steinerUnaryThinLoadStepTime] using
      steinerUnaryThinLoadStepMachine_run rows keys cells ceiling demand supply

/-- Cache the static parts of the native fractional request around the current table. -/
def encodeSteinerUnaryThinLoadStepCellFrame {n : ℕ} (rows keys : List (Fin n × Fin n))
    (ceiling : List Bool) (demand : Fin n × Fin n) (supply : ℕ) :
    List AutomaticThinSymbol × List AutomaticThinSymbol :=
  let frame := encodeSteinerUnaryThinLoadLoopCellFrame rows keys ceiling demand supply 0
  (automaticThinKey supply++frame.1.tail,frame.2)

theorem encodeSteinerUnaryThinLoadStep_cells {n : ℕ} (rows keys : List (Fin n × Fin n)) (cells : List (List Bool))
    (ceiling : List Bool) (demand : Fin n × Fin n) (supply : ℕ) :
    let frame := encodeSteinerUnaryThinLoadStepCellFrame rows keys ceiling demand supply
    encodeSteinerUnaryThinLoadStep rows keys cells ceiling demand supply =
      frame.1++(encodeSteinerUnaryBitCells cells).map steinerGraphSeedWordSymbol++frame.2 := by
  let frame := encodeSteinerUnaryThinLoadLoopCellFrame rows keys ceiling demand supply 0
  let data := (encodeSteinerUnaryBitCells cells).map steinerGraphSeedWordSymbol
  have shape : encodeSteinerUnaryThinLoadLoop rows keys cells ceiling demand supply 0 = frame.1++data++frame.2 :=
    encodeSteinerUnaryThinLoadLoop_cells rows keys cells ceiling demand supply 0
  have present : frame.1 ≠ [] := encodeSteinerUnaryThinLoadLoopCellFrame_prefix_ne_nil rows keys ceiling demand supply 0
  change automaticThinKey supply++(encodeSteinerUnaryThinLoadLoop rows keys cells ceiling demand supply 0).tail =
    (automaticThinKey supply++frame.1.tail)++data++frame.2
  rw [shape,List.tail_append_of_ne_nil (List.append_ne_nil_of_left_ne_nil present data),List.tail_append_of_ne_nil present]
  simp only [List.append_assoc]

/-- Every cut update preserves the encoded table length, including when no cut is taken. -/
theorem steinerThinLoadStep_tableLength {n : ℕ} (rows keys : List (Fin n × Fin n)) (cells : List (List Bool))
    (ceiling : List Bool) (demand : Fin n × Fin n) (supply : ℕ) :
    (encodeSteinerUnaryBitCells (steinerThinLoadStep rows keys cells ceiling demand supply).1).length =
      (encodeSteinerUnaryBitCells cells).length := by
  unfold steinerThinLoadStep steinerThinLoadLoop
  let active := steinerIntervalArcRows rows demand
  generalize steinerThinLoadFuel supply = fuel
  induction fuel generalizing cells with
  | zero => rfl
  | succ fuel ih =>
    rw [steinerThinPreparedLoadLoop]
    change (encodeSteinerUnaryBitCells
      (match steinerThinPreparedLoadStep active keys cells ceiling demand.1 demand.2 supply with
      | none => (cells,0)
      | some next =>
        let tail := steinerThinPreparedLoadLoop active keys ceiling demand.1 demand.2 supply fuel next
        (tail.1,tail.2+1)).1).length = _
    split
    · rfl
    · rename_i next report
      exact (ih next).trans (steinerThinPreparedLoadStep_length active keys cells next ceiling demand.1 demand.2 supply report)

end OnlineReachabilityPreservers
