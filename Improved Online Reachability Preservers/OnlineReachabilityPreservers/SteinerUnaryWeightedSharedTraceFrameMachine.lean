import OnlineReachabilityPreservers.SteinerUnaryWeightedRequestFieldsMachine
import OnlineReachabilityPreservers.SteinerStackMountedReturn

/-! Reuse the initialized table and fixed weighted fields when preparing the chronological trace. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

/-- Separate the startup fields, external input boundaries, and translated trace symbols. -/
abbrev SteinerWeightedSharedTraceSymbol := Unit ⊕ (SteinerWeightedBootSymbol ⊕ SteinerWeightedStoredTraceSymbol)
private abbrev SharedSymbol := SteinerWeightedSharedTraceSymbol
private def sharedBoundary : SharedSymbol := Sum.inl ()

/-- Translate a symbol of the native weighted startup machine. -/
def steinerWeightedSharedTraceBootSymbol (symbol : SteinerWeightedBootSymbol) : SteinerWeightedSharedTraceSymbol :=
  Sum.inr (Sum.inl symbol)

/-- Translate a symbol of the native chronological weighted trace machine. -/
def steinerWeightedSharedTraceStoredSymbol (symbol : SteinerWeightedStoredTraceSymbol) : SteinerWeightedSharedTraceSymbol :=
  Sum.inr (Sum.inr symbol)

private abbrev sharedBoot := steinerWeightedSharedTraceBootSymbol
private abbrev sharedTrace := steinerWeightedSharedTraceStoredSymbol
private def sharedRaw (symbol : Option Bool) : SharedSymbol := sharedBoot (Sum.inr (Sum.inr symbol))
private def sharedRawWord (word : List (Option Bool)) : List SharedSymbol := word.map sharedRaw
private def sharedField (word : List (Option Bool)) : List SharedSymbol := sharedRawWord word++[sharedBoundary]
private def sharedTallies (count : ℕ) : List (Option Bool) := List.replicate count (some true)
private def sharedArcWord {n : ℕ} (arcs : List (Fin n × Fin n)) : List (Option Bool) :=
  encodeSteinerUnaryArcRows (arcs.map steinerUnaryArcValues)

private def sharedDemand {n : ℕ} (request : WeightedNetworkRequestRows (Fin n)) : List SharedSymbol :=
  sharedField (sharedTallies request.source.val)++sharedField (sharedTallies request.target.val)++
    sharedField (sharedArcWord request.free)

/-- The frame after the native startup output begins with an outer separator. -/
def encodeSteinerUnaryWeightedSharedTraceSuffix {n : ℕ} (arcs : List (Fin n × Fin n))
    (requests : List (WeightedNetworkRequestRows (Fin n))) : List SteinerWeightedSharedTraceSymbol :=
  sharedBoundary::(sharedField (sharedArcWord arcs)++sharedField (sharedTallies n)++requests.flatMap sharedDemand)

/-- Supply the native startup output, paid arcs and vertex count once, then the changing demand fields. -/
def encodeSteinerUnaryWeightedSharedTraceFrame {n : ℕ} (prices : List ((Fin n × Fin n) × Option ℕ))
    (arcs : List (Fin n × Fin n)) (requests : List (WeightedNetworkRequestRows (Fin n))) :
    List SteinerWeightedSharedTraceSymbol :=
  (steinerUnaryWeightedBootAnswer prices).map sharedBoot++encodeSteinerUnaryWeightedSharedTraceSuffix arcs requests

/-- The output is the exact initial table and all packets for the weighted trace machine. -/
def steinerUnaryWeightedSharedTraceFrameAnswer {n : ℕ} (prices : List ((Fin n × Fin n) × Option ℕ))
    (arcs : List (Fin n × Fin n)) (requests : List (WeightedNetworkRequestRows (Fin n))) :
    List SteinerWeightedSharedTraceSymbol :=
  let total := steinerWeightedPriceTotal prices
  let supply := max 1 total
  let fuel := (supply.log2+1)*total+1
  (encodeSteinerUnaryWeightedStoredTrace arcs supply.bits supply fuel requests (steinerWeightedInitialRowsFromPrices prices)).map sharedTrace

private abbrev SharedChild := steinerUnaryWeightedRequestFieldsMachine
private instance : Fintype SharedChild.Λ := SharedChild.ΛFin
private instance : Fintype SharedChild.σ := SharedChild.σFin

private inductive SharedField where
  | fuel | paid | supply | vertices | ceiling | source | target | free
  deriving DecidableEq

private instance : Fintype SharedField where
  elems := {.fuel,.paid,.supply,.vertices,.ceiling,.source,.target,.free}
  complete := by intro field; cases field <;> simp

private def sharedFixed : SharedField → Bool
  | .fuel | .paid | .supply | .vertices | .ceiling => true
  | _ => false

private inductive SharedLabel where
  | read (part : SharedField)
  | table
  | prepare (part : SharedField)
  | send (part : SharedField)
  | restore (part : SharedField)
  | record
  | clear (part : SharedField)
  | finish
  | child (label : SharedChild.Λ)
  deriving Fintype

private inductive SharedPort where
  | request | reply | input | answer | replay | archive | field (part : SharedField)
  deriving DecidableEq

private def sharedSlot : SharedPort → Fin 17
  | .request => 0
  | .reply => 1
  | .input => 5
  | .answer => 6
  | .field .fuel => 7
  | .field .paid => 8
  | .field .supply => 9
  | .field .vertices => 10
  | .field .ceiling => 11
  | .field .source => 12
  | .field .target => 13
  | .field .free => 14
  | .replay => 15
  | .archive => 16

private abbrev SharedRegister := Option SharedSymbol × SharedChild.σ
private abbrev SharedCode := StackMachineTag.Program (Fin 17) SharedSymbol SharedLabel SharedRegister
private def sharedInitial : SharedRegister := (none,SharedChild.initialState)
private def sharedGoto (label : SharedLabel) : SharedCode := load (fun _ => sharedInitial) (goto fun _ => label)
private def sharedHalt : SharedCode := load (fun _ => sharedInitial) halt
private def sharedPop (port : SharedPort) (next : SharedCode) : SharedCode :=
  pop (sharedSlot port) (fun _ value => (value,SharedChild.initialState)) next
private def sharedPush (port : SharedPort) (value : SharedRegister → SharedSymbol) (next : SharedCode) : SharedCode :=
  push (sharedSlot port) value next
private def sharedKeep (port : SharedPort) (next : SharedCode) : SharedCode :=
  sharedPush port (fun read => read.1.getD sharedBoundary) next

private def sharedChildWord : SteinerWeightedRequestAssemblerSymbol → SharedSymbol
  | .inl none => sharedBoundary
  | .inl (some raw) => sharedRaw raw
  | .inr symbol => sharedTrace symbol

private def sharedChildRead : SharedSymbol → Option SteinerWeightedRequestAssemblerSymbol
  | .inl () => some (.inl none)
  | .inr (.inl (.inr (.inr raw))) => some (.inl (some raw))
  | .inr (.inr symbol) => some (.inr symbol)
  | _ => none

private def sharedChildTag :
    StackMachineTag SteinerWeightedRequestAssemblerSymbol SharedSymbol SharedChild.Λ SharedLabel SharedChild.σ SharedRegister where
  writeSymbol := sharedChildWord
  readSymbol := sharedChildRead
  writeLabel := .child
  writeRegister r := (none,r)
  readRegister := Prod.snd
  read_written_symbol := by
    intro symbol
    cases symbol with
    | inl port => cases port <;> rfl
    | inr raw => rfl
  read_written_register _ := rfl

private def sharedSlots : Fin 5 ↪ Fin 17 where
  toFun i := i.castLE (by decide)
  inj' := fun _ _ same => Fin.ext (congrArg (Fin.val : Fin 17 → ℕ) same)

private def sharedChildStart : SharedLabel := .child SharedChild.main

private def sharedReadEnd : SharedField → SharedLabel
  | .fuel => .read .ceiling
  | .ceiling => .read .supply
  | .supply => .table
  | .paid => .read .vertices
  | .vertices => .read .source
  | .source => .read .target
  | .target => .read .free
  | .free => .prepare .ceiling

private def sharedSendEnd : SharedField → SharedLabel
  | .ceiling => .prepare .free
  | .free => .prepare .vertices
  | .vertices => .prepare .target
  | .target => .prepare .supply
  | .supply => .prepare .paid
  | .paid => .prepare .source
  | .source => .prepare .fuel
  | .fuel => sharedChildStart

private def sharedClearEnd : SharedField → SharedLabel
  | .fuel => .clear .paid
  | .paid => .clear .supply
  | .supply => .clear .vertices
  | .vertices => .clear .ceiling
  | _ => .finish

private def sharedIsOuter : Option SharedSymbol → Bool
  | some (.inl ()) => true
  | _ => false
private def sharedIsWordEnd : Option SharedSymbol → Bool
  | some (.inr (.inl (.inr (.inr none)))) => true
  | _ => false
private def sharedIsBootEnd : Option SharedSymbol → Bool
  | some (.inr (.inl (.inl ()))) => true
  | _ => false

private def sharedAtEnd (part : SharedField) : Option SharedSymbol → Bool :=
  match part with
  | .fuel | .ceiling => sharedIsWordEnd
  | .supply => sharedIsBootEnd
  | _ => sharedIsOuter

private def sharedTableSymbol : Option SharedSymbol → SharedSymbol
  | some (.inr (.inl (.inr (.inl row)))) => sharedTrace (steinerWeightedRequestFrameTableSymbol row)
  | _ => sharedBoundary

private def sharedProgram : SharedLabel → SharedCode
  | .read part => sharedPop .input <|
    branch (fun r => r.1.isSome)
      (branch (fun r => sharedAtEnd part r.1) (sharedGoto (sharedReadEnd part))
        (sharedKeep (.field part) (sharedGoto (.read part))))
      (if part = .source then sharedGoto (.clear .fuel) else sharedHalt)
  | .table => sharedPop .input <|
    branch (fun r => r.1.isSome)
      (branch (fun r => sharedIsOuter r.1)
        (sharedPush .archive (fun _ => sharedTrace (Sum.inl ())) (sharedGoto (.read .paid)))
        (sharedPush .archive (fun r => sharedTableSymbol r.1) (sharedGoto .table)))
      sharedHalt
  | .prepare part => sharedPush .request (fun _ => sharedBoundary) (sharedGoto (.send part))
  | .send part => sharedPop (.field part) <|
    branch (fun r => r.1.isSome)
      (sharedKeep .request (if sharedFixed part then sharedKeep .replay (sharedGoto (.send part)) else sharedGoto (.send part)))
      (sharedGoto (if sharedFixed part then .restore part else sharedSendEnd part))
  | .restore part => sharedPop .replay <|
    branch (fun r => r.1.isSome)
      (sharedKeep (.field part) (sharedGoto (.restore part))) (sharedGoto (sharedSendEnd part))
  | .record => sharedPop .reply <|
    branch (fun r => r.1.isSome)
      (sharedKeep .archive (sharedGoto .record)) (sharedGoto (.read .source))
  | .clear part => sharedPop (.field part) <|
    branch (fun r => r.1.isSome) (sharedGoto (.clear part)) (sharedGoto (sharedClearEnd part))
  | .finish => sharedPop .archive <|
    branch (fun r => r.1.isSome) (sharedKeep .answer (sharedGoto .finish)) sharedHalt
  | .child label => StackIndexEmbedding.statement sharedSlots
    (sharedChildTag.returningStatement .record (SharedChild.m label))

/-- Frame every supplied demand using one copy of the fixed weighted context. -/
abbrev steinerUnaryWeightedSharedTraceFrameMachine : FinTM2 where
  K := Fin 17
  k₀ := 5
  k₁ := 6
  Γ _ := SharedSymbol
  Λ := SharedLabel
  main := .read .fuel
  σ := SharedRegister
  initialState := sharedInitial
  m := sharedProgram

@[ext]
private structure SharedTapes where
  request : List SharedSymbol := []
  reply : List SharedSymbol := []
  input : List SharedSymbol := []
  answer : List SharedSymbol := []
  replay : List SharedSymbol := []
  archive : List SharedSymbol := []
  fields : SharedField → List SharedSymbol := fun _ => []

private def sharedGet (tapes : SharedTapes) : SharedPort → List SharedSymbol
  | .request => tapes.request
  | .reply => tapes.reply
  | .input => tapes.input
  | .answer => tapes.answer
  | .replay => tapes.replay
  | .archive => tapes.archive
  | .field part => tapes.fields part

private def sharedPut (tapes : SharedTapes) (port : SharedPort) (word : List SharedSymbol) : SharedTapes :=
  match port with
  | .request => {tapes with request := word}
  | .reply => {tapes with reply := word}
  | .input => {tapes with input := word}
  | .answer => {tapes with answer := word}
  | .replay => {tapes with replay := word}
  | .archive => {tapes with archive := word}
  | .field part => {tapes with fields := Function.update tapes.fields part word}

private def sharedStacks (tapes : SharedTapes) : Fin 17 → List SharedSymbol :=
  ![tapes.request,tapes.reply,[],[],[],tapes.input,tapes.answer,tapes.fields .fuel,tapes.fields .paid,tapes.fields .supply,
    tapes.fields .vertices,tapes.fields .ceiling,tapes.fields .source,tapes.fields .target,tapes.fields .free,tapes.replay,tapes.archive]

private def sharedCfg (label : Option SharedLabel) (tapes : SharedTapes) : steinerUnaryWeightedSharedTraceFrameMachine.Cfg :=
  ⟨label,sharedInitial,sharedStacks tapes⟩

private abbrev SharedRun (a b : steinerUnaryWeightedSharedTraceFrameMachine.Cfg) (time : ℕ) :=
  EvalsToInTime steinerUnaryWeightedSharedTraceFrameMachine.step a (some b) time

private def sharedOne {a b : steinerUnaryWeightedSharedTraceFrameMachine.Cfg}
    (step : steinerUnaryWeightedSharedTraceFrameMachine.step a = some b) : SharedRun a b 1 := ⟨⟨1,step⟩,le_rfl⟩

private def sharedThen {a b c : steinerUnaryWeightedSharedTraceFrameMachine.Cfg} {x y : ℕ}
    (first : SharedRun a b x) (next : SharedRun b c y) : SharedRun a c (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ first next

private def sharedWithin {a b : steinerUnaryWeightedSharedTraceFrameMachine.Cfg} {x y : ℕ}
    (run : SharedRun a b x) (fits : x ≤ y) : SharedRun a b y :=
  ⟨run.toEvalsTo,run.steps_le_m.trans fits⟩

private theorem sharedTapeRead (tapes : SharedTapes) (port : SharedPort) :
    sharedStacks tapes (sharedSlot port) = sharedGet tapes port := by
  cases port with
  | field part => cases part <;> rfl
  | _ => rfl

private theorem sharedTapeWrite (tapes : SharedTapes) (port : SharedPort) (word : List SharedSymbol) :
    Function.update (sharedStacks tapes) (sharedSlot port) word = sharedStacks (sharedPut tapes port word) := by
  cases port with
  | field part => cases part <;> funext i <;> fin_cases i <;> rfl
  | _ => funext i; fin_cases i <;> rfl

private theorem sharedGetPut (tapes : SharedTapes) (port read : SharedPort) (word : List SharedSymbol) :
    sharedGet (sharedPut tapes port word) read = if read = port then word else sharedGet tapes read := by
  cases port <;> cases read <;> simp [sharedPut,sharedGet,Function.update]

private theorem sharedPutPut (tapes : SharedTapes) (port : SharedPort) (first second : List SharedSymbol) :
    sharedPut (sharedPut tapes port first) port second = sharedPut tapes port second := by
  cases port <;> simp [sharedPut,Function.update_idem]

private theorem sharedTapesEq {a b : SharedTapes} (equal : ∀ port, sharedGet a port = sharedGet b port) : a = b :=
  SharedTapes.ext (equal .request) (equal .reply) (equal .input) (equal .answer) (equal .replay) (equal .archive)
    (funext fun field => equal (.field field))

private theorem sharedPutsCommute (tapes : SharedTapes) (source target : SharedPort) (ne : source ≠ target)
    (input output : List SharedSymbol) :
    sharedPut (sharedPut tapes source input) target output = sharedPut (sharedPut tapes target output) source input := by
  apply sharedTapesEq
  intro port
  by_cases first : port = source
  · subst port; simp [sharedGetPut,ne]
  · by_cases second : port = target
    · subst port; simp [sharedGetPut,first]
    · simp [sharedGetPut,first,second]

private def sharedPushWord (tapes : SharedTapes) (port : SharedPort) (word : List SharedSymbol) : SharedTapes :=
  sharedPut tapes port (word++sharedGet tapes port)

private theorem sharedPushWord_append (tapes : SharedTapes) (port : SharedPort) (first rest : List SharedSymbol) :
    sharedPushWord (sharedPushWord tapes port rest) port first = sharedPushWord tapes port (first++rest) := by
  simp only [sharedPushWord,sharedGetPut,ite_true,sharedPutPut,List.append_assoc]

private theorem sharedPushWord_nil (tapes : SharedTapes) (port : SharedPort) : sharedPushWord tapes port [] = tapes := by
  apply sharedTapesEq
  intro read
  simp only [sharedPushWord,List.nil_append,sharedGetPut]
  split
  · next eq => rw [eq]
  · rfl

private theorem sharedPushWord_put (tapes : SharedTapes) (source target : SharedPort) (ne : source ≠ target)
    (input word : List SharedSymbol) :
    sharedPushWord (sharedPut tapes source input) target word = sharedPut (sharedPushWord tapes target word) source input := by
  simp only [sharedPushWord,sharedGetPut,ite_eq_right ne.symm]
  exact sharedPutsCommute tapes source target ne input _

private def sharedEndMarker : SharedField → SharedSymbol
  | .fuel | .ceiling => sharedRaw none
  | .supply => sharedBoot (Sum.inl ())
  | _ => sharedBoundary

private theorem sharedFieldNonMarker (part : SharedField) (raw : Option Bool)
    (fuel : part = .fuel → raw ≠ none) (ceiling : part = .ceiling → raw ≠ none) :
    sharedAtEnd part (some (sharedRaw raw)) = false := by
  cases part <;> try rfl
  · cases raw with
    | none => exact (fuel rfl rfl).elim
    | some bit => rfl
  · cases raw with
    | none => exact (ceiling rfl rfl).elim
    | some bit => rfl

private theorem sharedFieldMarker (part : SharedField) : sharedAtEnd part (some (sharedEndMarker part)) = true := by
  cases part <;> rfl

private theorem sharedReadOne (part : SharedField) (raw : SharedSymbol) (tail : List SharedSymbol) (tapes : SharedTapes)
    (safe : sharedAtEnd part (some raw) = false) :
    steinerUnaryWeightedSharedTraceFrameMachine.step
      (sharedCfg (some (.read part)) (sharedPut tapes .input (raw::tail))) =
      some (sharedCfg (some (.read part))
        (sharedPut (sharedPushWord tapes (.field part) [raw]) .input tail)) := by
  change some (TM2.stepAux (sharedProgram (.read part)) sharedInitial (sharedStacks (sharedPut tapes .input (raw::tail)))) = _
  simp only [sharedProgram,sharedPop,TM2.stepAux,sharedTapeRead,sharedTapeWrite,sharedGetPut,sharedPutPut,
    List.head?_cons,List.tail_cons,Option.isSome_some,Bool.cond_true,ite_true,safe,Bool.cond_false,sharedKeep,
    sharedPush,Option.getD_some]
  change some (TM2.stepAux (sharedGoto (.read part)) _
    (sharedStacks (sharedPushWord (sharedPut tapes .input tail) (.field part) [raw]))) = _
  rw [sharedPushWord_put _ _ _ (by intro impossible; cases impossible)]
  rfl

private theorem sharedReadEndStep (part : SharedField) (tail : List SharedSymbol) (tapes : SharedTapes) :
    steinerUnaryWeightedSharedTraceFrameMachine.step
      (sharedCfg (some (.read part)) (sharedPut tapes .input (sharedEndMarker part::tail))) =
      some (sharedCfg (some (sharedReadEnd part)) (sharedPut tapes .input tail)) := by
  change some (TM2.stepAux (sharedProgram (.read part)) sharedInitial
    (sharedStacks (sharedPut tapes .input (sharedEndMarker part::tail)))) = _
  simp only [sharedProgram,sharedPop,TM2.stepAux,sharedTapeRead,sharedTapeWrite,sharedGetPut,sharedPutPut,
    List.head?_cons,List.tail_cons,Option.isSome_some,Bool.cond_true,ite_true,sharedFieldMarker]
  rfl

private def sharedReadField (part : SharedField) (word tail : List SharedSymbol) (tapes : SharedTapes)
    (safe : ∀ s ∈ word, sharedAtEnd part (some s) = false) :
    SharedRun (sharedCfg (some (.read part)) (sharedPut tapes .input (word++sharedEndMarker part::tail)))
      (sharedCfg (some (sharedReadEnd part)) (sharedPut (sharedPushWord tapes (.field part) word.reverse) .input tail))
      (word.length+1) := by
  induction word generalizing tapes with
  | nil =>
    rw [List.reverse_nil,sharedPushWord_nil]
    exact sharedOne (sharedReadEndStep part tail tapes)
  | cons raw word ih =>
    have one := sharedOne (sharedReadOne part raw (word++sharedEndMarker part::tail) tapes (safe raw List.mem_cons_self))
    have rest := ih (sharedPushWord tapes (.field part) [raw]) (fun s present => safe s (List.mem_cons_of_mem _ present))
    have all := sharedThen one rest
    rw [sharedPushWord_append] at all
    simpa only [List.cons_append,List.reverse_cons,List.length_cons,Nat.add_left_comm,Nat.add_assoc] using all

private def sharedReadRaw (part : SharedField) (word : List (Option Bool)) (tail : List SharedSymbol) (tapes : SharedTapes)
    (noEmpty : part = .fuel ∨ part = .ceiling → none ∉ word) :
    SharedRun (sharedCfg (some (.read part)) (sharedPut tapes .input (sharedRawWord word++sharedEndMarker part::tail)))
      (sharedCfg (some (sharedReadEnd part)) (sharedPut (sharedPushWord tapes (.field part) (sharedRawWord word).reverse) .input tail))
      (word.length+1) := by
  apply sharedWithin (sharedReadField part (sharedRawWord word) tail tapes ?_) (by simp [sharedRawWord])
  intro s member
  obtain ⟨raw,present,rfl⟩ := List.mem_map.mp member
  exact sharedFieldNonMarker part raw (fun h eq => noEmpty (.inl h) (eq ▸ present))
    (fun h eq => noEmpty (.inr h) (eq ▸ present))

private def sharedAlignmentInput (symbol : SteinerAlignmentSymbol) : SharedSymbol := sharedBoot (Sum.inr (Sum.inl symbol))
private def sharedAlignmentOutput (symbol : SteinerAlignmentSymbol) : SharedSymbol :=
  sharedTrace (steinerWeightedRequestFrameTableSymbol symbol)

private theorem sharedTableOne (symbol : SteinerAlignmentSymbol) (tapes : SharedTapes) (tail : List SharedSymbol) :
    steinerUnaryWeightedSharedTraceFrameMachine.step
      (sharedCfg (some .table) (sharedPut tapes .input (sharedAlignmentInput symbol::tail))) =
      some (sharedCfg (some .table) (sharedPut (sharedPushWord tapes .archive [sharedAlignmentOutput symbol]) .input tail)) := by
  change some (TM2.stepAux (sharedProgram .table) sharedInitial
    (sharedStacks (sharedPut tapes .input (sharedAlignmentInput symbol::tail)))) = _
  simp only [sharedProgram,sharedPop,TM2.stepAux,sharedTapeRead,sharedTapeWrite,sharedGetPut,sharedPutPut,
    List.head?_cons,List.tail_cons,Option.isSome_some,Bool.cond_true,ite_true,sharedAlignmentInput,
    steinerWeightedSharedTraceBootSymbol,sharedIsOuter,
    Bool.cond_false,sharedPush,sharedTableSymbol]
  change some (TM2.stepAux (sharedGoto .table) _
    (sharedStacks (sharedPushWord (sharedPut tapes .input tail) .archive [sharedAlignmentOutput symbol]))) = _
  rw [sharedPushWord_put _ _ _ (by decide)]
  rfl

private theorem sharedTableEnd (tapes : SharedTapes) (tail : List SharedSymbol) :
    steinerUnaryWeightedSharedTraceFrameMachine.step
      (sharedCfg (some .table) (sharedPut tapes .input (sharedBoundary::tail))) =
      some (sharedCfg (some (.read .paid)) (sharedPut (sharedPushWord tapes .archive [sharedTrace (Sum.inl ())]) .input tail)) := by
  change some (TM2.stepAux (sharedProgram .table) sharedInitial (sharedStacks (sharedPut tapes .input (sharedBoundary::tail)))) = _
  simp only [sharedProgram,sharedPop,TM2.stepAux,sharedTapeRead,sharedTapeWrite,sharedGetPut,sharedPutPut,
    List.head?_cons,List.tail_cons,Option.isSome_some,Bool.cond_true,ite_true,sharedBoundary,sharedIsOuter,sharedPush]
  change some (TM2.stepAux (sharedGoto (.read .paid)) _
    (sharedStacks (sharedPushWord (sharedPut tapes .input tail) .archive [sharedTrace (Sum.inl ())]))) = _
  rw [sharedPushWord_put _ _ _ (by decide)]
  rfl

private def sharedReadTable (table : List SteinerAlignmentSymbol) (tail : List SharedSymbol) (tapes : SharedTapes) :
    SharedRun (sharedCfg (some .table) (sharedPut tapes .input (table.map sharedAlignmentInput++sharedBoundary::tail)))
      (sharedCfg (some (.read .paid)) (sharedPut
        (sharedPushWord tapes .archive (sharedTrace (Sum.inl ())::(table.map sharedAlignmentOutput).reverse)) .input tail))
      (table.length+1) := by
  induction table generalizing tapes with
  | nil => exact sharedOne (sharedTableEnd tapes tail)
  | cons symbol table ih =>
    have first := sharedOne (sharedTableOne symbol tapes (table.map sharedAlignmentInput++sharedBoundary::tail))
    have rest := ih (sharedPushWord tapes .archive [sharedAlignmentOutput symbol])
    have all := sharedThen first rest
    rw [sharedPushWord_append] at all
    simpa only [List.map_cons,List.cons_append,List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,
      Nat.add_left_comm,Nat.add_assoc] using all

private def sharedPrepend (ports : List SharedPort) (data : List SharedSymbol)
    (words : SharedTapes) : SharedTapes :=
  ports.foldl (fun ws port => sharedPut ws port (data++sharedGet ws port)) words

private theorem sharedPrependRead (ports : List SharedPort) (unique : ports.Nodup)
    (data : List SharedSymbol) (words : SharedTapes) (port : SharedPort) :
    sharedGet (sharedPrepend ports data words) port =
      if port ∈ ports then data++sharedGet words port else sharedGet words port := by
  induction ports generalizing words with
  | nil => simp [sharedPrepend]
  | cons first rest ih =>
    let next := sharedPut words first (data++sharedGet words first)
    have separate := List.nodup_cons.mp unique
    change sharedGet (sharedPrepend rest data next) port =
      if port ∈ first::rest then data++sharedGet words port else sharedGet words port
    rw [ih separate.2,sharedGetPut]
    by_cases same : port = first
    · subst port; simp [separate.1]
    · simp [same,List.mem_cons]

private theorem sharedPrependEmpty (ports : List SharedPort) (unique : ports.Nodup) (words : SharedTapes) :
    sharedPrepend ports [] words = words := by
  apply sharedTapesEq
  intro port
  simp only [sharedPrependRead ports unique,List.nil_append,ite_self]

private theorem sharedPrependAppend (ports : List SharedPort) (unique : ports.Nodup)
    (first second : List SharedSymbol) (words : SharedTapes) :
    sharedPrepend ports first (sharedPrepend ports second words) = sharedPrepend ports (first++second) words := by
  apply sharedTapesEq
  intro port
  by_cases present : port ∈ ports <;> simp [sharedPrependRead ports unique,present,List.append_assoc]

private theorem sharedPrependWrite (ports : List SharedPort) (unique : ports.Nodup)
    (part : SharedPort) (apart : part ∉ ports) (prefixWord data : List SharedSymbol) (words : SharedTapes) :
    sharedPrepend ports prefixWord (sharedPut words part data) =
      sharedPut (sharedPrepend ports prefixWord words) part data := by
  apply sharedTapesEq
  intro port
  by_cases same : port = part
  · subst port
    simp [sharedPrependRead ports unique,sharedGetPut,apart]
  · simp [sharedPrependRead ports unique,sharedGetPut,same]

private inductive SharedTransfer where
  | send (part : SharedField) | restore (part : SharedField) | record | clear (part : SharedField) | finish

private def sharedTransferLabel : SharedTransfer → SharedLabel
  | .send part => .send part
  | .restore part => .restore part
  | .record => .record
  | .clear part => .clear part
  | .finish => .finish

private def sharedTransferSource : SharedTransfer → SharedPort
  | .send part | .clear part => .field part
  | .restore _ => .replay
  | .record => .reply
  | .finish => .archive

private def sharedTransferDest : SharedTransfer → List SharedPort
  | .send part => if sharedFixed part then [.request,.replay] else [.request]
  | .restore part => [.field part]
  | .record => [.archive]
  | .clear _ => []
  | .finish => [.answer]

private def sharedTransferEnd : SharedTransfer → Option SharedLabel
  | .send part => some (if sharedFixed part then .restore part else sharedSendEnd part)
  | .restore part => some (sharedSendEnd part)
  | .record => some (.read .source)
  | .clear part => some (sharedClearEnd part)
  | .finish => none

private def sharedKeepMany (ports : List SharedPort) (rest : SharedCode) : SharedCode :=
  ports.foldr sharedKeep rest

private theorem sharedTransferCode (part : SharedTransfer) :
    sharedProgram (sharedTransferLabel part) =
      sharedPop (sharedTransferSource part) (branch (fun r => r.1.isSome)
        (sharedKeepMany (sharedTransferDest part) (sharedGoto (sharedTransferLabel part)))
        ((sharedTransferEnd part).elim sharedHalt sharedGoto)) := by
  cases part with
  | send field => cases status : sharedFixed field <;> simp only [sharedProgram,sharedTransferLabel,sharedTransferDest,
      sharedTransferSource,sharedTransferEnd,status,Bool.false_eq_true,ite_true,ite_false,Option.elim_some] <;> rfl
  | _ => rfl

private theorem sharedTransferUnique (part : SharedTransfer) : (sharedTransferDest part).Nodup := by
  cases part with
  | send field => cases field <;> decide
  | restore field => cases field <;> decide
  | record => decide
  | clear field => cases field <;> decide
  | finish => decide

private theorem sharedTransferApart (part : SharedTransfer) : sharedTransferSource part ∉ sharedTransferDest part := by
  cases part with
  | send field => cases field <;> decide
  | restore field => cases field <;> decide
  | record => decide
  | clear field => cases field <;> decide
  | finish => decide

private theorem sharedKeepManyAux (ports : List SharedPort) (symbol : SharedSymbol) (rest : SharedCode) (tapes : SharedTapes) :
    TM2.stepAux (sharedKeepMany ports rest) (some symbol,SharedChild.initialState) (sharedStacks tapes) =
      TM2.stepAux rest (some symbol,SharedChild.initialState) (sharedStacks (sharedPrepend ports [symbol] tapes)) := by
  induction ports generalizing tapes with
  | nil => rfl
  | cons port ports ih =>
    change TM2.stepAux (sharedKeepMany ports rest) _ (Function.update (sharedStacks tapes)
      (sharedSlot port) (symbol::sharedStacks tapes (sharedSlot port))) = _
    rw [sharedTapeRead,sharedTapeWrite]
    exact ih _

private theorem sharedTransferOne (part : SharedTransfer) (symbol : SharedSymbol) (tail : List SharedSymbol)
    (tapes : SharedTapes) :
    steinerUnaryWeightedSharedTraceFrameMachine.step
      (sharedCfg (some (sharedTransferLabel part)) (sharedPut tapes (sharedTransferSource part) (symbol::tail))) =
      some (sharedCfg (some (sharedTransferLabel part))
        (sharedPut (sharedPrepend (sharedTransferDest part) [symbol] tapes) (sharedTransferSource part) tail)) := by
  change some (TM2.stepAux (sharedProgram (sharedTransferLabel part)) sharedInitial
    (sharedStacks (sharedPut tapes (sharedTransferSource part) (symbol::tail)))) = _
  simp only [sharedTransferCode,sharedPop,TM2.stepAux,sharedTapeRead,sharedGetPut,ite_true,List.head?_cons,List.tail_cons,
    Option.isSome_some,Bool.cond_true,sharedTapeWrite,sharedPutPut]
  rw [sharedKeepManyAux,sharedPrependWrite _ (sharedTransferUnique part) _ (sharedTransferApart part)]
  rfl

private theorem sharedTransferLast (part : SharedTransfer) (tapes : SharedTapes) :
    steinerUnaryWeightedSharedTraceFrameMachine.step
      (sharedCfg (some (sharedTransferLabel part)) (sharedPut tapes (sharedTransferSource part) [])) =
      some (sharedCfg (sharedTransferEnd part) (sharedPut tapes (sharedTransferSource part) [])) := by
  change some (TM2.stepAux (sharedProgram (sharedTransferLabel part)) sharedInitial
    (sharedStacks (sharedPut tapes (sharedTransferSource part) []))) = _
  simp only [sharedTransferCode,sharedPop,TM2.stepAux,sharedTapeRead,sharedGetPut,ite_true,List.head?_nil,List.tail_nil,
    Option.isSome_none,Bool.cond_false,sharedTapeWrite,sharedPutPut]
  cases sharedTransferEnd part <;> rfl

private def sharedTransfer (part : SharedTransfer) (word : List SharedSymbol) (tapes : SharedTapes) :
    SharedRun (sharedCfg (some (sharedTransferLabel part)) (sharedPut tapes (sharedTransferSource part) word))
      (sharedCfg (sharedTransferEnd part)
        (sharedPut (sharedPrepend (sharedTransferDest part) word.reverse tapes) (sharedTransferSource part) []))
      (word.length+1) := by
  induction word generalizing tapes with
  | nil =>
    rw [List.reverse_nil,sharedPrependEmpty _ (sharedTransferUnique part)]
    exact sharedOne (sharedTransferLast part tapes)
  | cons symbol word ih =>
    have first := sharedOne (sharedTransferOne part symbol word tapes)
    have all := sharedThen first (ih (sharedPrepend (sharedTransferDest part) [symbol] tapes))
    rw [sharedPrependAppend _ (sharedTransferUnique part)] at all
    simpa only [List.reverse_cons,List.length_cons,Nat.add_comm] using all

private theorem sharedPrepare (part : SharedField) (tapes : SharedTapes) :
    steinerUnaryWeightedSharedTraceFrameMachine.step (sharedCfg (some (.prepare part)) tapes) =
      some (sharedCfg (some (.send part)) (sharedPushWord tapes .request [sharedBoundary])) := by
  change some (TM2.stepAux (sharedProgram (.prepare part)) sharedInitial (sharedStacks tapes)) = _
  simp only [sharedProgram,sharedPush,TM2.stepAux,sharedTapeRead,sharedTapeWrite,sharedPushWord,List.singleton_append]
  rfl

private theorem sharedInputEmpty (tapes : SharedTapes) :
    steinerUnaryWeightedSharedTraceFrameMachine.step (sharedCfg (some (.read .source)) (sharedPut tapes .input [])) =
      some (sharedCfg (some (.clear .fuel)) (sharedPut tapes .input [])) := by
  change some (TM2.stepAux (sharedProgram (.read .source)) sharedInitial (sharedStacks (sharedPut tapes .input []))) = _
  simp only [sharedProgram,sharedPop,TM2.stepAux,sharedTapeRead,sharedTapeWrite,sharedGetPut,ite_true,List.head?_nil,
    List.tail_nil,Option.isSome_none,Bool.cond_false,sharedPutPut]
  rfl

private theorem sharedPutSelf (tapes : SharedTapes) (port : SharedPort) :
    sharedPut tapes port (sharedGet tapes port) = tapes := by
  apply sharedTapesEq
  intro read
  rw [sharedGetPut]
  split
  · next eq => rw [eq]
  · rfl

private def sharedBuildField (part : SharedField) (word : List SharedSymbol) (tapes : SharedTapes)
    (emptyReplay : tapes.replay = []) :
    SharedRun (sharedCfg (some (.prepare part)) (sharedPut tapes (.field part) word.reverse))
      (sharedCfg (some (sharedSendEnd part))
        (sharedPut (sharedPushWord tapes .request (word++[sharedBoundary])) (.field part)
          (if sharedFixed part then word.reverse else []))) (2*word.length+3) := by
  let stamp := sharedPushWord tapes .request [sharedBoundary]
  let queued := sharedPushWord tapes .request (word++[sharedBoundary])
  let emptied := sharedPut queued (.field part) []
  have fieldRequest : SharedPort.field part ≠ .request := by intro impossible; cases impossible
  have fieldReplay : SharedPort.field part ≠ .replay := by intro impossible; cases impossible
  have first := sharedOne (sharedPrepare part (sharedPut tapes (.field part) word.reverse))
  rw [sharedPushWord_put _ _ _ fieldRequest] at first
  have send := sharedTransfer (.send part) word.reverse stamp
  rw [List.reverse_reverse,List.length_reverse] at send
  have pending : sharedPushWord stamp .request word = queued :=
    sharedPushWord_append tapes .request word [sharedBoundary]
  cases fixed : sharedFixed part with
  | false =>
    have destination : sharedPrepend (sharedTransferDest (.send part)) word stamp = queued := by
      simp only [sharedTransferDest,fixed,Bool.false_eq_true,ite_false,sharedPrepend,List.foldl_cons,List.foldl_nil]
      exact pending
    rw [destination] at send
    simp only [sharedTransferLabel,sharedTransferSource,sharedTransferEnd,fixed,Bool.false_eq_true,ite_false] at send ⊢
    exact sharedWithin (sharedThen first send) (by omega)
  | true =>
    have destination : sharedPrepend (sharedTransferDest (.send part)) word stamp = sharedPut queued .replay word := by
      simp only [sharedTransferDest,fixed,ite_true,sharedPrepend,List.foldl_cons,List.foldl_nil]
      change sharedPushWord (sharedPushWord stamp .request word) .replay word = _
      rw [pending]
      have empty : sharedGet queued .replay = [] := by
        simp only [queued,sharedPushWord,sharedGetPut,show SharedPort.replay ≠ .request by decide,ite_false]
        exact emptyReplay
      rw [sharedPushWord,empty,List.append_nil]
    rw [destination] at send
    simp only [sharedTransferLabel,sharedTransferSource,sharedTransferEnd,fixed,ite_true] at send ⊢
    rw [sharedPutsCommute _ _ _ fieldReplay.symm] at send
    have restore := sharedTransfer (.restore part) word emptied
    simp only [sharedTransferSource,sharedTransferLabel,sharedTransferDest,sharedTransferEnd,sharedPrepend,List.foldl_cons,List.foldl_nil] at restore
    have restored : sharedPut (sharedPut emptied (.field part)
        (word.reverse++sharedGet emptied (.field part))) .replay [] =
        sharedPut queued (.field part) word.reverse := by
      have blank : sharedGet emptied (.field part) = [] := by simp only [emptied,sharedGetPut,ite_true]
      rw [blank,List.append_nil]
      change sharedPut (sharedPut (sharedPut queued (.field part) []) (.field part) word.reverse) .replay [] = _
      rw [sharedPutPut,sharedPutsCommute _ _ _ fieldReplay]
      have empty : sharedGet queued .replay = [] := by
        simp only [queued,sharedPushWord,sharedGetPut,show SharedPort.replay ≠ .request by decide,ite_false]
        exact emptyReplay
      rw [← empty,sharedPutSelf]
    rw [restored] at restore
    have all := sharedThen (sharedThen first send) restore
    exact sharedWithin all (by omega)

private def sharedFieldValue (fields : SteinerWeightedRequestFields) : SharedField → List (Option Bool)
  | .fuel => fields.fuel
  | .paid => fields.paid
  | .supply => fields.supply
  | .vertices => fields.vertices
  | .ceiling => fields.ceiling
  | .source => fields.source
  | .target => fields.target
  | .free => fields.free

private def sharedFieldStacks (fields : SteinerWeightedRequestFields) : SharedField → List SharedSymbol :=
  fun part => (sharedRawWord (sharedFieldValue fields part)).reverse

private def sharedOnlyFixed (fields : SteinerWeightedRequestFields) : SharedField → List SharedSymbol :=
  fun part => if sharedFixed part then sharedFieldStacks fields part else []

private def sharedBuildOrder : List SharedField := [.ceiling,.free,.vertices,.target,.supply,.paid,.source,.fuel]

private def sharedBuildChain : List SharedField → SharedLabel → Prop
  | [], label => label = sharedChildStart
  | part::rest, label => label = .prepare part ∧ sharedBuildChain rest (sharedSendEnd part)

private def sharedFieldPacket (fields : SteinerWeightedRequestFields) (part : SharedField) : List SharedSymbol :=
  sharedField (sharedFieldValue fields part)

private theorem sharedEncodeFields (fields : SteinerWeightedRequestFields) :
    (encodeSteinerUnaryWeightedRequestFields fields).map sharedChildWord =
      sharedBuildOrder.reverse.flatMap (sharedFieldPacket fields) := by
  have tagField (word : List (Option Bool)) : (encodeSteinerUnaryWeightedRequestField word).map sharedChildWord = sharedField word := by
    rw [encodeSteinerUnaryWeightedRequestField,List.map_append,List.map_map,List.map_singleton]
    rfl
  have order : sharedBuildOrder.reverse = [.fuel,.source,.paid,.supply,.target,.vertices,.free,.ceiling] := rfl
  simp only [encodeSteinerUnaryWeightedRequestFields_components,List.map_append,tagField,sharedFieldPacket,order,
    sharedFieldValue,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.append_assoc]

private def sharedFieldStep (tapes : SharedTapes) (part : SharedField) : SharedTapes :=
  let held := tapes.fields part
  sharedPut (sharedPushWord tapes .request (held.reverse++[sharedBoundary])) (.field part)
    (if sharedFixed part then held else [])

private theorem sharedFieldStep_fields (tapes : SharedTapes) (part read : SharedField) :
    (sharedFieldStep tapes part).fields read =
      if read = part then (if sharedFixed part then tapes.fields part else []) else tapes.fields read := by
  change sharedGet (sharedFieldStep tapes part) (.field read) = _
  have distinct : SharedPort.field read ≠ .request := by intro bad; cases bad
  simp only [sharedFieldStep,sharedPushWord,sharedGetPut,SharedPort.field.injEq,distinct,ite_false]
  rfl

private theorem sharedFieldStep_request (tapes : SharedTapes) (part : SharedField) :
    (sharedFieldStep tapes part).request = (tapes.fields part).reverse ++ sharedBoundary::tapes.request := by
  simp only [sharedFieldStep,sharedPushWord,sharedPut,sharedGet,List.append_assoc,List.singleton_append]

private def sharedFieldStepRun (tapes : SharedTapes) (part : SharedField) (replay : tapes.replay = []) :
    SharedRun (sharedCfg (some (.prepare part)) tapes)
      (sharedCfg (some (sharedSendEnd part)) (sharedFieldStep tapes part)) (2*(tapes.fields part).length+3) := by
  have run := sharedBuildField part (tapes.fields part).reverse tapes replay
  simp only [List.reverse_reverse,List.length_reverse] at run
  have same : sharedPut tapes (.field part) (tapes.fields part) = tapes := sharedPutSelf tapes (.field part)
  rw [same] at run
  exact run

private def sharedPackRun (parts : List SharedField) (start : SharedLabel) (chain : sharedBuildChain parts start)
    (tapes : SharedTapes) (replay : tapes.replay = []) (X : ℕ) (fits : ∀ part, (tapes.fields part).length ≤ X) :
    SharedRun (sharedCfg (some start) tapes)
      (sharedCfg (some sharedChildStart) (parts.foldl sharedFieldStep tapes)) (parts.length*(2*X+3)) := by
  induction parts generalizing start tapes with
  | nil =>
    change start = sharedChildStart at chain
    subst start
    exact ⟨⟨0,rfl⟩,Nat.zero_le _⟩
  | cons part rest ih =>
    obtain ⟨rfl,ordered⟩ := chain
    let next := sharedFieldStep tapes part
    have neutral : next.replay = [] := replay
    have nextFits (read : SharedField) : (next.fields read).length ≤ X := by
      rw [sharedFieldStep_fields]
      by_cases same : read = part
      · subst read
        rw [ite_eq_left rfl]
        split
        · exact fits part
        · exact Nat.zero_le _
      · simpa only [same,ite_false] using fits read
    have first := sharedWithin (sharedFieldStepRun tapes part replay) (y := 2*X+3) (by have fit := fits part; omega)
    have last := ih (sharedSendEnd part) ordered next neutral nextFits
    simpa only [List.length_cons,Nat.add_mul,Nat.one_mul,Nat.add_comm,List.foldl_cons] using sharedThen first last

private theorem sharedFullOrder : sharedBuildChain sharedBuildOrder (.prepare .ceiling) := by
  simp [sharedBuildChain,sharedBuildOrder,sharedSendEnd]

private theorem sharedPackedTapes (fields : SteinerWeightedRequestFields) (rest archive : List SharedSymbol) :
    sharedBuildOrder.foldl sharedFieldStep {input := rest,archive := archive,fields := sharedFieldStacks fields} =
      {input := rest,archive := archive,fields := sharedOnlyFixed fields,
        request := (encodeSteinerUnaryWeightedRequestFields fields).map sharedChildWord} := by
  apply sharedTapesEq
  intro port
  cases port with
  | request =>
    rw [sharedEncodeFields]
    simp [sharedGet,sharedBuildOrder,sharedFieldStep_request,sharedFieldStep_fields,sharedFieldStacks,sharedFieldPacket,
      sharedField,List.reverse_cons,List.append_assoc]
  | field part =>
    cases part <;> simp [sharedGet,sharedBuildOrder,sharedFieldStep_fields,sharedOnlyFixed,sharedFixed]
  | _ => rfl

private def sharedPackRequest (fields : SteinerWeightedRequestFields) (rest archive : List SharedSymbol) (X : ℕ)
    (fits : (encodeSteinerUnaryWeightedRequestFields fields).length ≤ X) :
    SharedRun (sharedCfg (some (.prepare .ceiling)) {input := rest,archive := archive,fields := sharedFieldStacks fields})
      (sharedCfg (some sharedChildStart) {
        input := rest
        archive := archive
        fields := sharedOnlyFixed fields
        request := (encodeSteinerUnaryWeightedRequestFields fields).map sharedChildWord}) (8*(2*X+3)) := by
  have each (part : SharedField) : (sharedFieldStacks fields part).length ≤ X := by
    rw [encodeSteinerUnaryWeightedRequestFields_length] at fits
    simp only [sharedFieldStacks,sharedRawWord,List.length_reverse,List.length_map]
    cases part <;> simp only [sharedFieldValue] <;> omega
  have run := sharedPackRun sharedBuildOrder (.prepare .ceiling) sharedFullOrder
    {input := rest,archive := archive,fields := sharedFieldStacks fields} rfl X each
  rw [sharedPackedTapes] at run
  exact run

private theorem sharedPassive (fields : SharedField → List SharedSymbol) (input archive : List SharedSymbol) (i : Fin 5) :
    sharedStacks {input := input,archive := archive,fields := fields} (sharedSlots i) = [] := by
  fin_cases i <;> rfl

private theorem sharedMount (fields : SharedField → List SharedSymbol) (input archive : List SharedSymbol) (port : Fin 5)
    (host : SharedPort) (same : sharedSlots port = sharedSlot host) (word : List SteinerWeightedRequestAssemblerSymbol)
    (cfg : SharedChild.Cfg) (label : SharedLabel)
    (atLabel : (sharedChildTag.returningConfiguration .record cfg).l = some label)
    (atReg : sharedChildTag.writeRegister cfg.var = sharedInitial)
    (atTapes : ∀ i, cfg.stk i = if i = port then word else []) :
    StackIndexEmbedding.mountedReturn sharedSlots sharedChildTag .record (sharedStacks {input := input,archive := archive,fields := fields}) cfg =
      sharedCfg (some label) (sharedPut {input := input,archive := archive,fields := fields} host (word.map sharedChildWord)) := by
  rw [StackIndexEmbedding.mountedReturn_mappedSingleton sharedSlots sharedChildTag .record _
    (sharedPassive fields input archive) cfg port word label _ atLabel atReg atTapes,same,sharedTapeWrite]
  rfl

set_option maxHeartbeats 800000 in
private noncomputable def sharedRunChild (fields : SteinerWeightedRequestFields) (input archive : List SharedSymbol) :
    SharedRun (sharedCfg (some sharedChildStart) {
        input := input
        archive := archive
        fields := sharedOnlyFixed fields
        request := (encodeSteinerUnaryWeightedRequestFields fields).map sharedChildWord})
      (sharedCfg (some .record) {
        input := input
        archive := archive
        fields := sharedOnlyFixed fields
        reply := (steinerWeightedRequestFrame fields).map sharedTrace})
      (5*(encodeSteinerUnaryWeightedRequestFields fields).length+12) := by
  let raw := encodeSteinerUnaryWeightedRequestFields fields
  let answer := steinerUnaryWeightedRequestFieldsAnswer fields
  let held := sharedOnlyFixed fields
  have first := sharedMount held input archive 0 .request rfl raw (initList SharedChild raw) sharedChildStart rfl rfl (fun _ => rfl)
  have last := sharedMount held input archive 1 .reply rfl answer (haltList SharedChild answer) .record rfl rfl (fun _ => rfl)
  have lifted := StackIndexEmbedding.mountedReturn_run sharedSlots sharedChildTag .record
    (sharedStacks {input := input,archive := archive,fields := held})
    (base := SharedChild.m) (host := sharedProgram) (fun _ => rfl) (steinerUnaryWeightedRequestFieldsMachine_run fields)
  rw [first,last] at lifted
  have result : answer.map sharedChildWord = (steinerWeightedRequestFrame fields).map sharedTrace := by
    change (steinerUnaryWeightedRequestFieldsAnswer fields).map sharedChildWord = _
    rw [steinerUnaryWeightedRequestFieldsAnswer,List.map_map]
    rfl
  rw [result] at lifted
  simp only [sharedPut,raw,held] at lifted
  exact lifted

private def sharedFixedFields {n : ℕ} (prices : List ((Fin n × Fin n) × Option ℕ))
    (arcs : List (Fin n × Fin n)) : SteinerWeightedRequestFields :=
  let total := steinerWeightedPriceTotal prices
  let supply := max 1 total
  let fuel := (supply.log2+1)*total+1
  ⟨sharedTallies fuel,[],sharedArcWord arcs,sharedTallies supply,[],sharedTallies n,[],supply.bits.map some⟩

private def sharedRequestFields {n : ℕ} (fields : SteinerWeightedRequestFields) (request : WeightedNetworkRequestRows (Fin n)) :
    SteinerWeightedRequestFields :=
  {fields with source := sharedTallies request.source.val,target := sharedTallies request.target.val,free := sharedArcWord request.free}

private theorem sharedFixedReplay {n : ℕ} (prices : List ((Fin n × Fin n) × Option ℕ)) (arcs : List (Fin n × Fin n))
    (request : WeightedNetworkRequestRows (Fin n)) :
    sharedOnlyFixed (sharedRequestFields (sharedFixedFields prices arcs) request) = sharedFieldStacks (sharedFixedFields prices arcs) := by
  funext part
  cases part <;> rfl

private def sharedStartupFrame (fields : SteinerWeightedRequestFields) (table : List SteinerAlignmentSymbol) : List SharedSymbol :=
  sharedRawWord fields.fuel++sharedRaw none::(sharedRawWord fields.ceiling++sharedRaw none::
    (sharedRawWord fields.supply++sharedBoot (Sum.inl ())::(table.map sharedAlignmentInput++sharedBoundary::
      (sharedField fields.paid++sharedField fields.vertices))))

private theorem sharedInputShape {n : ℕ} (prices : List ((Fin n × Fin n) × Option ℕ)) (arcs : List (Fin n × Fin n))
    (requests : List (WeightedNetworkRequestRows (Fin n))) :
    encodeSteinerUnaryWeightedSharedTraceFrame prices arcs requests =
      sharedStartupFrame (sharedFixedFields prices arcs) (encodeSteinerUnaryWeightedStateTable (steinerWeightedInitialRowsFromPrices prices))++
        requests.flatMap sharedDemand := by
  simp only [encodeSteinerUnaryWeightedSharedTraceFrame,encodeSteinerUnaryWeightedSharedTraceSuffix,
    steinerUnaryWeightedBootAnswer,steinerUnaryWeightedControlsAnswer,
    steinerWeightedFuel_eq,encodeSteinerUnaryWeightedControls,sharedStartupFrame,sharedFixedFields,sharedTallies,
    sharedRawWord,sharedRaw,List.map_append,List.map_cons,List.map_map,List.map_replicate,
    Function.comp_def,List.append_assoc,List.cons_append]
  rfl

private theorem sharedFuelNoNone {n : ℕ} (prices : List ((Fin n × Fin n) × Option ℕ)) (arcs : List (Fin n × Fin n)) :
    none ∉ (sharedFixedFields prices arcs).fuel := by
  simp [sharedFixedFields,sharedTallies]

private theorem sharedCeilingNoNone {n : ℕ} (prices : List ((Fin n × Fin n) × Option ℕ)) (arcs : List (Fin n × Fin n)) :
    none ∉ (sharedFixedFields prices arcs).ceiling := by
  simp [sharedFixedFields]

private def sharedStartup {n : ℕ} (prices : List ((Fin n × Fin n) × Option ℕ)) (arcs : List (Fin n × Fin n))
    (table : List SteinerAlignmentSymbol) (rest : List SharedSymbol) :
    let fields := sharedFixedFields prices arcs
    SharedRun (sharedCfg (some (.read .fuel)) {input := sharedStartupFrame fields table++rest})
      (sharedCfg (some (.read .source)) {
        input := rest
        fields := sharedFieldStacks fields
        archive := sharedTrace (Sum.inl ())::(table.map sharedAlignmentOutput).reverse})
      (sharedStartupFrame fields table).length := by
  let fields := sharedFixedFields prices arcs
  let vertexInput := sharedRawWord fields.vertices++sharedBoundary::rest
  let paidInput := sharedRawWord fields.paid++sharedBoundary::vertexInput
  let afterSupply := table.map sharedAlignmentInput++sharedBoundary::paidInput
  let afterCeiling := sharedRawWord fields.supply++sharedBoot (Sum.inl ())::afterSupply
  let afterFuel := sharedRawWord fields.ceiling++sharedRaw none::afterCeiling
  let tapes : SharedTapes := {}
  let fuelTape := sharedPushWord tapes (.field .fuel) (sharedRawWord fields.fuel).reverse
  let ceilingTape := sharedPushWord fuelTape (.field .ceiling) (sharedRawWord fields.ceiling).reverse
  let supplyTape := sharedPushWord ceilingTape (.field .supply) (sharedRawWord fields.supply).reverse
  let tableTape := sharedPushWord supplyTape .archive (sharedTrace (Sum.inl ())::(table.map sharedAlignmentOutput).reverse)
  let paidTape := sharedPushWord tableTape (.field .paid) (sharedRawWord fields.paid).reverse
  let vertexTape := sharedPushWord paidTape (.field .vertices) (sharedRawWord fields.vertices).reverse
  have fuel := sharedReadRaw .fuel fields.fuel afterFuel tapes (fun _ => sharedFuelNoNone prices arcs)
  have ceiling := sharedReadRaw .ceiling fields.ceiling afterCeiling fuelTape (fun _ => sharedCeilingNoNone prices arcs)
  have supply := sharedReadRaw .supply fields.supply afterSupply ceilingTape (by intro invalid; rcases invalid with h | h <;> cases h)
  have initial := sharedReadTable table paidInput supplyTape
  have paid := sharedReadRaw .paid fields.paid vertexInput tableTape
    (by intro invalid; rcases invalid with h | h <;> cases h)
  have vertices := sharedReadRaw .vertices fields.vertices rest paidTape
    (by intro invalid; rcases invalid with h | h <;> cases h)
  simp only [sharedEndMarker,sharedReadEnd] at fuel ceiling supply initial paid vertices
  have run := sharedThen (sharedThen (sharedThen (sharedThen (sharedThen fuel ceiling) supply) initial) paid) vertices
  have endTapes : vertexTape = {fields := sharedFieldStacks fields,archive := sharedTrace (Sum.inl ())::(table.map sharedAlignmentOutput).reverse} := by
    apply sharedTapesEq
    intro port
    cases port with
    | field part =>
      cases part <;> simp [vertexTape,paidTape,tableTape,supplyTape,ceilingTape,fuelTape,tapes,sharedPushWord,sharedPut,
        sharedGet,Function.update,sharedFieldStacks,sharedFieldValue,fields,sharedFixedFields,sharedRawWord]
    | archive =>
      simp [vertexTape,paidTape,tableTape,supplyTape,ceilingTape,fuelTape,tapes,sharedPushWord,sharedPut,sharedGet]
    | _ => rfl
  change SharedRun _ (sharedCfg (some (.read .source)) (sharedPut vertexTape .input rest)) _ at run
  rw [endTapes] at run
  have fit : fields.fuel.length+1+(fields.ceiling.length+1)+(fields.supply.length+1)+(table.length+1)+
      (fields.paid.length+1)+(fields.vertices.length+1) ≤ (sharedStartupFrame fields table).length := by
    simp only [sharedStartupFrame,sharedField,sharedRawWord,List.length_append,List.length_cons,List.length_nil,List.length_map]
    omega
  apply sharedWithin ?_ fit
  simpa only [sharedStartupFrame,afterFuel,afterCeiling,afterSupply,paidInput,vertexInput,sharedEndMarker,sharedField,sharedReadEnd,
    sharedPut,List.append_assoc,List.cons_append,List.singleton_append,List.nil_append] using run

private def sharedReadDemand {n : ℕ} (prices : List ((Fin n × Fin n) × Option ℕ)) (arcs : List (Fin n × Fin n))
    (request : WeightedNetworkRequestRows (Fin n)) (rest archive : List SharedSymbol) :
    let fixed := sharedFixedFields prices arcs
    let fields := sharedRequestFields fixed request
    SharedRun (sharedCfg (some (.read .source)) {input := sharedDemand request++rest,archive := archive,fields := sharedFieldStacks fixed})
      (sharedCfg (some (.prepare .ceiling)) {input := rest,archive := archive,fields := sharedFieldStacks fields})
      (sharedDemand request).length := by
  let fixed := sharedFixedFields prices arcs
  let fields := sharedRequestFields fixed request
  let tapes : SharedTapes := {archive := archive,fields := sharedFieldStacks fixed}
  let sourceTape := sharedPushWord tapes (.field .source) (sharedRawWord fields.source).reverse
  let targetTape := sharedPushWord sourceTape (.field .target) (sharedRawWord fields.target).reverse
  let freeTape := sharedPushWord targetTape (.field .free) (sharedRawWord fields.free).reverse
  let freeInput := sharedRawWord fields.free++sharedBoundary::rest
  let targetInput := sharedRawWord fields.target++sharedBoundary::freeInput
  have source := sharedReadRaw .source fields.source targetInput tapes
    (by intro invalid; rcases invalid with h | h <;> cases h)
  have target := sharedReadRaw .target fields.target freeInput sourceTape
    (by intro invalid; rcases invalid with h | h <;> cases h)
  have free := sharedReadRaw .free fields.free rest targetTape (by intro invalid; rcases invalid with h | h <;> cases h)
  simp only [sharedEndMarker,sharedReadEnd] at source target free
  have run := sharedThen (sharedThen source target) free
  have endTapes : freeTape = {archive := archive,fields := sharedFieldStacks fields} := by
    apply sharedTapesEq
    intro port
    cases port with
    | field part =>
      cases part <;> simp [freeTape,targetTape,sourceTape,tapes,sharedPushWord,sharedPut,sharedGet,Function.update,
        sharedFieldStacks,sharedFieldValue,fields,fixed,sharedFixedFields,sharedRequestFields,sharedRawWord]
    | _ => rfl
  change SharedRun _ (sharedCfg (some (.prepare .ceiling)) (sharedPut freeTape .input rest)) _ at run
  rw [endTapes] at run
  have fit : fields.source.length+1+(fields.target.length+1)+(fields.free.length+1) ≤ (sharedDemand request).length := by
    simp only [sharedDemand,sharedField,sharedRawWord,fields,sharedRequestFields,List.length_append,List.length_cons,
      List.length_nil,List.length_map]
    omega
  apply sharedWithin ?_ fit
  simpa only [sharedDemand,sharedField,sharedReadEnd,sharedEndMarker,sharedPut,fields,sharedRequestFields,targetInput,freeInput,
    List.append_assoc,List.cons_append,List.singleton_append,List.nil_append] using run

private def sharedCommonSize (fields : SteinerWeightedRequestFields) : ℕ :=
  fields.fuel.length+fields.paid.length+fields.supply.length+fields.vertices.length+fields.ceiling.length

private theorem sharedStartupLength (fields : SteinerWeightedRequestFields) (table : List SteinerAlignmentSymbol) :
    (sharedStartupFrame fields table).length = sharedCommonSize fields+table.length+6 := by
  simp only [sharedStartupFrame,sharedCommonSize,sharedField,sharedRawWord,List.length_append,List.length_cons,List.length_map,
    List.length_nil]
  omega

private theorem sharedDemandLength {n : ℕ} (request : WeightedNetworkRequestRows (Fin n)) :
    (sharedDemand request).length =
      (sharedTallies request.source.val).length+(sharedTallies request.target.val).length+(sharedArcWord request.free).length+3 := by
  simp only [sharedDemand,sharedField,sharedRawWord,List.length_append,List.length_cons,List.length_map,List.length_nil]
  omega

private theorem sharedPrefixFits {n : ℕ} (fields : SteinerWeightedRequestFields) (request : WeightedNetworkRequestRows (Fin n))
    (table : List SteinerAlignmentSymbol) :
    (encodeSteinerUnaryWeightedRequestFields (sharedRequestFields fields request)).length ≤
      (sharedStartupFrame fields table).length+(sharedDemand request).length := by
  rw [encodeSteinerUnaryWeightedRequestFields_length,sharedStartupLength,sharedDemandLength]
  simp only [sharedCommonSize,sharedRequestFields]
  omega

private theorem sharedDemandCount {n : ℕ} (requests : List (WeightedNetworkRequestRows (Fin n))) :
    requests.length ≤ (requests.flatMap sharedDemand).length := by
  induction requests with
  | nil => exact le_rfl
  | cons request rest ih =>
    have row := sharedDemandLength request
    simp only [List.flatMap_cons,List.length_append,List.length_cons]
    omega

private theorem sharedDemandFits {n : ℕ} (requests : List (WeightedNetworkRequestRows (Fin n)))
    (request : WeightedNetworkRequestRows (Fin n)) (present : request ∈ requests) :
    (sharedDemand request).length ≤ (requests.flatMap sharedDemand).length := by
  induction requests with
  | nil => exact (List.not_mem_nil present).elim
  | cons head rest ih =>
    rcases List.mem_cons.mp present with rfl | member
    · simp only [List.flatMap_cons,List.length_append]
      exact Nat.le_add_right _ _
    · simp only [List.flatMap_cons,List.length_append]
      exact (ih member).trans (Nat.le_add_left _ _)

private theorem sharedPacketLength (fields : SteinerWeightedRequestFields) (X : ℕ)
    (fits : (encodeSteinerUnaryWeightedRequestFields fields).length ≤ X) :
    ((steinerWeightedRequestFrame fields).map sharedTrace).length ≤ 2*X+9 := by
  have size := steinerUnaryWeightedRequestFieldsAnswer_length fields
  have supply : fields.supply.length ≤ (encodeSteinerUnaryWeightedRequestFields fields).length := by
    rw [encodeSteinerUnaryWeightedRequestFields_length]
    omega
  simp only [steinerUnaryWeightedRequestFieldsAnswer,List.length_map] at size ⊢
  omega

private def sharedPacket {n : ℕ} (fields : SteinerWeightedRequestFields) (request : WeightedNetworkRequestRows (Fin n)) :
    List SharedSymbol :=
  (steinerWeightedRequestFrame (sharedRequestFields fields request)).map sharedTrace

private theorem sharedTraceAnswerShape {n : ℕ} (prices : List ((Fin n × Fin n) × Option ℕ)) (arcs : List (Fin n × Fin n))
    (requests : List (WeightedNetworkRequestRows (Fin n))) :
    steinerUnaryWeightedSharedTraceFrameAnswer prices arcs requests =
      ((encodeSteinerUnaryWeightedStateTable (steinerWeightedInitialRowsFromPrices prices)).map sharedAlignmentOutput)++
        sharedTrace (Sum.inl ())::requests.flatMap (sharedPacket (sharedFixedFields prices arcs)) := by
  unfold steinerUnaryWeightedSharedTraceFrameAnswer
  dsimp only
  rw [steinerWeightedRequestFrame_trace]
  simp only [steinerWeightedRequestFrameTable,List.map_append,List.map_cons,List.map_map,List.map_flatMap]
  rfl

set_option maxHeartbeats 800000 in
private noncomputable def sharedRunDemand {n : ℕ} (prices : List ((Fin n × Fin n) × Option ℕ)) (arcs : List (Fin n × Fin n))
    (request : WeightedNetworkRequestRows (Fin n)) (rest archive : List SharedSymbol) (X : ℕ)
    (short : (sharedDemand request).length ≤ X)
    (fits : (encodeSteinerUnaryWeightedRequestFields (sharedRequestFields (sharedFixedFields prices arcs) request)).length ≤ X) :
    let fixed := sharedFixedFields prices arcs
    SharedRun (sharedCfg (some (.read .source)) {input := sharedDemand request++rest,archive := archive,fields := sharedFieldStacks fixed})
      (sharedCfg (some (.read .source)) {
        input := rest
        archive := (sharedPacket fixed request).reverse++archive
        fields := sharedFieldStacks fixed}) (24*X+46) := by
  let fixed := sharedFixedFields prices arcs
  let fields := sharedRequestFields fixed request
  let packet := sharedPacket fixed request
  have read := sharedReadDemand prices arcs request rest archive
  have pack := sharedPackRequest fields rest archive X fits
  have framed := sharedRunChild fields rest archive
  have output := sharedTransfer .record packet {input := rest,archive := archive,fields := sharedOnlyFixed fields}
  simp only [sharedTransferLabel,sharedTransferSource,sharedTransferDest,sharedTransferEnd,sharedPrepend,
    List.foldl_cons,List.foldl_nil,sharedPut,sharedGet] at output
  have kept : sharedOnlyFixed fields = sharedFieldStacks fixed := sharedFixedReplay prices arcs request
  rw [kept] at output framed
  have all := sharedThen (sharedThen (sharedThen read pack) framed) output
  have packetBound : packet.length ≤ 2*X+9 := sharedPacketLength fields X fits
  apply sharedWithin all
  change (encodeSteinerUnaryWeightedRequestFields fields).length ≤ X at fits
  omega

set_option maxHeartbeats 800000 in
private noncomputable def sharedRunRequests {n : ℕ} (prices : List ((Fin n × Fin n) × Option ℕ)) (arcs : List (Fin n × Fin n))
    (requests : List (WeightedNetworkRequestRows (Fin n))) (archive : List SharedSymbol) (X : ℕ)
    (lengths : ∀ request ∈ requests, (sharedDemand request).length ≤ X)
    (fits : ∀ request ∈ requests, (encodeSteinerUnaryWeightedRequestFields (sharedRequestFields (sharedFixedFields prices arcs) request)).length ≤ X) :
    let fixed := sharedFixedFields prices arcs
    SharedRun (sharedCfg (some (.read .source)) {input := requests.flatMap sharedDemand,archive := archive,fields := sharedFieldStacks fixed})
      (sharedCfg (some (.read .source)) {
        archive := (requests.flatMap (sharedPacket fixed)).reverse++archive
        fields := sharedFieldStacks fixed}) (requests.length*(24*X+46)) := by
  induction requests generalizing archive with
  | nil => exact ⟨⟨0,rfl⟩,Nat.zero_le _⟩
  | cons request rest ih =>
    let fixed := sharedFixedFields prices arcs
    let firstPacket := sharedPacket fixed request
    have first := sharedRunDemand prices arcs request (rest.flatMap sharedDemand) archive X
      (lengths request List.mem_cons_self) (fits request List.mem_cons_self)
    have next := ih (firstPacket.reverse++archive)
      (fun request present => lengths request (List.mem_cons_of_mem _ present))
      (fun request present => fits request (List.mem_cons_of_mem _ present))
    have run := sharedThen first next
    change SharedRun (sharedCfg (some (.read .source)) {
        input := (request::rest).flatMap sharedDemand
        archive := archive
        fields := sharedFieldStacks fixed})
      (sharedCfg (some (.read .source)) {
        archive := ((request::rest).flatMap (sharedPacket fixed)).reverse++archive
        fields := sharedFieldStacks fixed}) _
    rw [List.flatMap_cons,List.flatMap_cons,List.reverse_append,List.append_assoc,List.length_cons,Nat.succ_mul,
      Nat.add_comm (rest.length*(24*X+46)) (24*X+46)]
    exact run

private theorem sharedArchiveLength {n : ℕ} (fields : SteinerWeightedRequestFields)
    (requests : List (WeightedNetworkRequestRows (Fin n))) (X : ℕ)
    (fits : ∀ request ∈ requests, (encodeSteinerUnaryWeightedRequestFields (sharedRequestFields fields request)).length ≤ X) :
    (requests.flatMap (sharedPacket fields)).length ≤ requests.length*(2*X+9) := by
  induction requests with
  | nil => exact Nat.zero_le _
  | cons request rest ih =>
    have one := sharedPacketLength (sharedRequestFields fields request) X (fits request List.mem_cons_self)
    have next := ih (fun request member => fits request (List.mem_cons_of_mem _ member))
    rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul,Nat.add_comm]
    change (sharedPacket fields request).length ≤ 2*X+9 at one
    exact Nat.add_le_add next one

private def sharedClearSlot (tapes : SharedTapes) (part : SharedField) :
    SharedRun (sharedCfg (some (.clear part)) tapes)
      (sharedCfg (some (sharedClearEnd part)) (sharedPut tapes (.field part) [])) ((tapes.fields part).length+1) := by
  have run := sharedTransfer (.clear part) (sharedGet tapes (.field part)) tapes
  simp only [sharedTransferLabel,sharedTransferSource,sharedTransferDest,sharedTransferEnd,sharedPrepend,List.foldl_nil,
    sharedPutSelf] at run
  exact run

private def sharedClearContext {n : ℕ} (prices : List ((Fin n × Fin n) × Option ℕ)) (arcs : List (Fin n × Fin n))
    (archive : List SharedSymbol) (X : ℕ) (each : ∀ part, (sharedFieldStacks (sharedFixedFields prices arcs) part).length ≤ X) :
    SharedRun (sharedCfg (some (.read .source)) {archive := archive,fields := sharedFieldStacks (sharedFixedFields prices arcs)})
      (sharedCfg (some .finish) {archive := archive}) (5*X+6) := by
  let tapes : SharedTapes := {archive := archive,fields := sharedFieldStacks (sharedFixedFields prices arcs)}
  let noFuel := sharedPut tapes (.field .fuel) []
  let noPaid := sharedPut noFuel (.field .paid) []
  let noSupply := sharedPut noPaid (.field .supply) []
  let noVertices := sharedPut noSupply (.field .vertices) []
  let noCeiling := sharedPut noVertices (.field .ceiling) []
  have empty := sharedOne (sharedInputEmpty tapes)
  have fuel := sharedClearSlot tapes .fuel
  have paid := sharedClearSlot noFuel .paid
  have supply := sharedClearSlot noPaid .supply
  have vertices := sharedClearSlot noSupply .vertices
  have ceiling := sharedClearSlot noVertices .ceiling
  have all := sharedThen (sharedThen (sharedThen (sharedThen (sharedThen empty fuel) paid) supply) vertices) ceiling
  have complete : noCeiling = {archive := archive} := by
    apply sharedTapesEq
    intro port
    cases port with
    | field part => cases part <;> rfl
    | _ => rfl
  change SharedRun (sharedCfg (some (.read .source)) tapes) (sharedCfg (some .finish) noCeiling) _ at all
  rw [complete] at all
  apply sharedWithin all
  have F := each .fuel
  have A := each .paid
  have S := each .supply
  have N := each .vertices
  have C := each .ceiling
  change 1+((sharedFieldStacks (sharedFixedFields prices arcs) .fuel).length+1)+
    ((sharedFieldStacks (sharedFixedFields prices arcs) .paid).length+1)+
    ((sharedFieldStacks (sharedFixedFields prices arcs) .supply).length+1)+
    ((sharedFieldStacks (sharedFixedFields prices arcs) .vertices).length+1)+
    ((sharedFieldStacks (sharedFixedFields prices arcs) .ceiling).length+1) ≤ 5*X+6
  omega

private theorem sharedInit (word : List SharedSymbol) :
    initList steinerUnaryWeightedSharedTraceFrameMachine word = sharedCfg (some (.read .fuel)) {input := word} := by
  apply congrArg (fun stk : Fin 17 → List SharedSymbol => (⟨some (.read .fuel),sharedInitial,stk⟩ :
    steinerUnaryWeightedSharedTraceFrameMachine.Cfg))
  funext i
  fin_cases i <;> rfl

private theorem sharedDone (word : List SharedSymbol) :
    haltList steinerUnaryWeightedSharedTraceFrameMachine word = sharedCfg none {answer := word} := by
  apply congrArg (fun stk : Fin 17 → List SharedSymbol => (⟨none,sharedInitial,stk⟩ : steinerUnaryWeightedSharedTraceFrameMachine.Cfg))
  funext i
  fin_cases i <;> rfl

/-- The shared-frame machine uses a quadratic transition bound in its actual compact input. -/
def steinerUnaryWeightedSharedTraceFrameTime (size : ℕ) : ℕ := 26*size^2+62*size+8

private theorem sharedWholeBounds {n : ℕ} (prices : List ((Fin n × Fin n) × Option ℕ)) (arcs : List (Fin n × Fin n))
    (requests : List (WeightedNetworkRequestRows (Fin n))) :
    let X := (encodeSteinerUnaryWeightedSharedTraceFrame prices arcs requests).length
    let fixed := sharedFixedFields prices arcs
    let table := encodeSteinerUnaryWeightedStateTable (steinerWeightedInitialRowsFromPrices prices)
    (sharedStartupFrame fixed table).length ≤ X ∧ requests.length ≤ X ∧ table.length+1 ≤ X ∧
    (∀ request ∈ requests, (sharedDemand request).length ≤ X) ∧
    (∀ request ∈ requests, (encodeSteinerUnaryWeightedRequestFields (sharedRequestFields fixed request)).length ≤ X) ∧
    (∀ part, (sharedFieldStacks fixed part).length ≤ X) := by
  let X := (encodeSteinerUnaryWeightedSharedTraceFrame prices arcs requests).length
  let fixed := sharedFixedFields prices arcs
  let table := encodeSteinerUnaryWeightedStateTable (steinerWeightedInitialRowsFromPrices prices)
  let H := (sharedStartupFrame fixed table).length
  let I := (requests.flatMap sharedDemand).length
  have split : X = H+I := by
    change (encodeSteinerUnaryWeightedSharedTraceFrame prices arcs requests).length = _
    rw [sharedInputShape,List.length_append]
  have halved : H ≤ X := by omega
  have requestsFit : I ≤ X := by omega
  have startupSize : H = sharedCommonSize fixed+table.length+6 := sharedStartupLength fixed table
  refine ⟨halved,(sharedDemandCount requests).trans requestsFit,?_,?_,?_,?_⟩
  · change table.length+1 ≤ X
    omega
  · exact fun request present => (sharedDemandFits requests request present).trans requestsFit
  · intro request present
    have child := sharedPrefixFits fixed request table
    have demand : (sharedDemand request).length ≤ I := sharedDemandFits requests request present
    change (encodeSteinerUnaryWeightedRequestFields (sharedRequestFields fixed request)).length ≤ H+(sharedDemand request).length at child
    change (encodeSteinerUnaryWeightedRequestFields (sharedRequestFields fixed request)).length ≤ X
    omega
  · intro part
    change (sharedFieldStacks fixed part).length ≤ X
    simp only [sharedFieldStacks,sharedRawWord,List.length_reverse,List.length_map]
    simp only [sharedCommonSize] at startupSize
    cases part with
    | fuel => change fixed.fuel.length ≤ X; omega
    | paid => change fixed.paid.length ≤ X; omega
    | supply => change fixed.supply.length ≤ X; omega
    | vertices => change fixed.vertices.length ≤ X; omega
    | ceiling => change fixed.ceiling.length ≤ X; omega
    | source => exact Nat.zero_le _
    | target => exact Nat.zero_le _
    | free => exact Nat.zero_le _

/-- Sending the prepared requests adds only a quadratic number of output symbols. -/
theorem steinerUnaryWeightedSharedTraceFrameAnswer_length_le {n : ℕ} (prices : List ((Fin n × Fin n) × Option ℕ))
    (arcs : List (Fin n × Fin n)) (requests : List (WeightedNetworkRequestRows (Fin n))) :
    let X := (encodeSteinerUnaryWeightedSharedTraceFrame prices arcs requests).length
    (steinerUnaryWeightedSharedTraceFrameAnswer prices arcs requests).length ≤ 2*X^2+10*X := by
  let X := (encodeSteinerUnaryWeightedSharedTraceFrame prices arcs requests).length
  let fields := sharedFixedFields prices arcs
  let table := encodeSteinerUnaryWeightedStateTable (steinerWeightedInitialRowsFromPrices prices)
  obtain ⟨_,number,tableFits,_,fits,_⟩ := sharedWholeBounds prices arcs requests
  have packets := (sharedArchiveLength fields requests X fits).trans (Nat.mul_le_mul_right _ number)
  rw [sharedTraceAnswerShape,List.length_append,List.length_map,List.length_cons]
  change table.length+1 ≤ X at tableFits
  change table.length+((requests.flatMap (sharedPacket fields)).length+1) ≤ 2*X^2+10*X
  have balance : X*(2*X+9) = 2*X^2+9*X := by ring
  rw [balance] at packets
  omega

/-- One native pass shares the fixed fields and returns the exact chronological input. -/
noncomputable def steinerUnaryWeightedSharedTraceFrameMachine_run {n : ℕ} (prices : List ((Fin n × Fin n) × Option ℕ))
    (arcs : List (Fin n × Fin n)) (requests : List (WeightedNetworkRequestRows (Fin n))) :
    let input := encodeSteinerUnaryWeightedSharedTraceFrame prices arcs requests
    TM2OutputsInTime steinerUnaryWeightedSharedTraceFrameMachine input
      (some (steinerUnaryWeightedSharedTraceFrameAnswer prices arcs requests))
      (steinerUnaryWeightedSharedTraceFrameTime input.length) := by
  let input := encodeSteinerUnaryWeightedSharedTraceFrame prices arcs requests
  let X := input.length
  let fixed := sharedFixedFields prices arcs
  let table := encodeSteinerUnaryWeightedStateTable (steinerWeightedInitialRowsFromPrices prices)
  let packetHistory := requests.flatMap (sharedPacket fixed)
  let prefixArchive := sharedTrace (Sum.inl ())::(table.map sharedAlignmentOutput).reverse
  let archive := packetHistory.reverse++prefixArchive
  let answer := (table.map sharedAlignmentOutput)++sharedTrace (Sum.inl ())::packetHistory
  obtain ⟨setupBound,number,tableFits,short,fits,each⟩ := sharedWholeBounds prices arcs requests
  have startup := sharedStartup prices arcs table (requests.flatMap sharedDemand)
  have requestsRun := sharedRunRequests prices arcs requests prefixArchive X short fits
  have clear := sharedClearContext prices arcs archive X each
  have finish := sharedTransfer .finish archive {}
  simp only [sharedTransferLabel,sharedTransferSource,sharedTransferDest,sharedTransferEnd,sharedPrepend,List.foldl_cons,
    List.foldl_nil,sharedPut,sharedGet,List.append_nil] at finish
  have restore : archive.reverse = answer := by
    simp only [archive,answer,prefixArchive,List.reverse_append,List.reverse_cons,List.reverse_reverse,List.append_assoc,
      List.singleton_append]
  rw [restore] at finish
  have all := sharedThen (sharedThen (sharedThen startup requestsRun) clear) finish
  have wholeAnswer : answer = steinerUnaryWeightedSharedTraceFrameAnswer prices arcs requests :=
    (sharedTraceAnswerShape prices arcs requests).symm
  have archiveLength : archive.length = answer.length := by rw [← restore,List.length_reverse]
  have outputBound := steinerUnaryWeightedSharedTraceFrameAnswer_length_le prices arcs requests
  change (steinerUnaryWeightedSharedTraceFrameAnswer prices arcs requests).length ≤ 2*X^2+10*X at outputBound
  change (sharedStartupFrame fixed table).length ≤ X at setupBound
  change requests.length ≤ X at number
  have arrivals := Nat.mul_le_mul_right (24*X+46) number
  have balances : X*(24*X+46) = 24*X^2+46*X := by ring
  rw [balances] at arrivals
  have inputEq : input = sharedStartupFrame fixed table++requests.flatMap sharedDemand := sharedInputShape prices arcs requests
  change SharedRun (initList _ input) (haltList _ _) (steinerUnaryWeightedSharedTraceFrameTime X)
  rw [sharedInit,sharedDone,inputEq,← wholeAnswer]
  apply sharedWithin all
  change (sharedStartupFrame fixed table).length+requests.length*(24*X+46)+(5*X+6)+(archive.length+1) ≤
    26*X^2+62*X+8
  rw [archiveLength,wholeAnswer]
  omega

/-- Preparing the trace from shared fields is native polynomial time. -/
noncomputable def steinerUnaryWeightedSharedTraceFrameMachine_polytime :
    TM2ComputableInPolyTime
      (fun request : Σ n : ℕ, List ((Fin n × Fin n) × Option ℕ) × List (Fin n × Fin n) ×
        List (WeightedNetworkRequestRows (Fin n)) => encodeSteinerUnaryWeightedSharedTraceFrame request.2.1 request.2.2.1 request.2.2.2)
      id (fun request => steinerUnaryWeightedSharedTraceFrameAnswer request.2.1 request.2.2.1 request.2.2.2) where
  tm := steinerUnaryWeightedSharedTraceFrameMachine
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time := Polynomial.C 26*Polynomial.X^2+Polynomial.C 62*Polynomial.X+Polynomial.C 8
  outputsFun request := by
    rcases request with ⟨n,prices,arcs,requests⟩
    simpa only [Equiv.refl,id_eq,List.map_id_fun,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X,
      Polynomial.eval_pow,steinerUnaryWeightedSharedTraceFrameTime] using
      steinerUnaryWeightedSharedTraceFrameMachine_run prices arcs requests

private theorem sharedArcWord_length_le {n : ℕ} (arcs : List (Fin n × Fin n)) :
    (sharedArcWord arcs).length ≤ arcs.length*(2*n+2) := by
  induction arcs with
  | nil => exact Nat.zero_le _
  | cons arc arcs ih =>
    have first := arc.1.isLt
    have last := arc.2.isLt
    change (encodeSteinerUnaryArcRows (arcs.map steinerUnaryArcValues)).length ≤ arcs.length*(2*n+2) at ih
    rw [sharedArcWord,List.map_cons,steinerUnaryArcValues,encodeSteinerUnaryArcRows_cons]
    simp only [List.length_append,List.length_cons,List.length_replicate]
    rw [Nat.succ_mul]
    omega

private theorem sharedDemand_length_le {n freeBound : ℕ} (request : WeightedNetworkRequestRows (Fin n))
    (count : request.free.length ≤ freeBound) :
    (sharedDemand request).length ≤ 2*n+3+freeBound*(2*n+2) := by
  have free := (sharedArcWord_length_le request.free).trans (Nat.mul_le_mul_right (2*n+2) count)
  have source := request.source.isLt
  have target := request.target.isLt
  rw [sharedDemandLength]
  simp only [sharedTallies,List.length_replicate]
  omega

private theorem sharedDemandList_length_le {n freeBound : ℕ} (requests : List (WeightedNetworkRequestRows (Fin n)))
    (free : ∀ request ∈ requests, request.free.length ≤ freeBound) :
    (requests.flatMap sharedDemand).length ≤ requests.length*(2*n+3+freeBound*(2*n+2)) := by
  induction requests with
  | nil => exact Nat.zero_le _
  | cons request rest ih =>
    have first := sharedDemand_length_le request (free request List.mem_cons_self)
    have next := ih (fun item inRest => free item (List.mem_cons_of_mem _ inRest))
    rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact Nat.add_le_add next first

/-- Bound the shared arc and demand suffix using the vertex and attachment counts. -/
theorem encodeSteinerUnaryWeightedSharedTraceSuffix_length_le {n : ℕ} (arcs : List (Fin n × Fin n))
    (requests : List (WeightedNetworkRequestRows (Fin n))) (freeBound : ℕ)
    (free : ∀ request ∈ requests, request.free.length ≤ freeBound) :
    (encodeSteinerUnaryWeightedSharedTraceSuffix arcs requests).length ≤
      arcs.length*(2*n+2)+n+3+requests.length*(2*n+3+freeBound*(2*n+2)) := by
  have arcSize := sharedArcWord_length_le arcs
  have requestSize := sharedDemandList_length_le requests free
  simp only [encodeSteinerUnaryWeightedSharedTraceSuffix,sharedField,sharedRawWord,sharedTallies,List.length_cons,
    List.length_append,List.length_map,List.length_replicate,List.length_nil]
  omega

end OnlineReachabilityPreservers
