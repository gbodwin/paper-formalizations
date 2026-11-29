import OnlineReachabilityPreservers.SteinerBinaryCeilingDivisionStepMachine

/-! Repeat native ceiling-division advances up to the supplied flow cap. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev CeilingLoopSymbol := SteinerAlignmentSymbol
private def ceilingLoopMark : CeilingLoopSymbol := Sum.inl none
private def ceilingLoopTally : CeilingLoopSymbol := Sum.inl (some true)
private def ceilingLoopFlag (pass : Bool) : CeilingLoopSymbol := Sum.inr (pass,true)
private abbrev ceilingLoopWord := encodeSteinerAlignmentWord

private def ceilingLoopPrefix (amount divisor : List Bool) : List CeilingLoopSymbol :=
  ceilingLoopWord amount++ceilingLoopMark::(ceilingLoopWord divisor++[ceilingLoopMark])

private def ceilingLoopCandidate (count multiple : List Bool) : List CeilingLoopSymbol :=
  ceilingLoopWord count++ceilingLoopMark::(ceilingLoopWord multiple++[ceilingLoopMark])

/-- The unary step budget precedes the two fixed words and the current candidate. -/
def encodeSteinerBinaryCeilingDivisionLoop (amount divisor count multiple : List Bool) (fuel : ℕ) : List CeilingLoopSymbol :=
  List.replicate fuel ceilingLoopTally++ceilingLoopMark::encodeSteinerBinaryCeilingDivisionStep amount divisor count multiple

/-- Return exactly the quotient word of the capped metered loop. -/
def steinerBinaryCeilingDivisionLoopAnswer (amount divisor count multiple : List Bool) (fuel : ℕ) : List CeilingLoopSymbol :=
  ceilingLoopWord (binaryCeilingDivLoopWithWork amount divisor fuel count multiple).1

private theorem ceilingLoopChildInput (amount divisor count multiple : List Bool) :
    encodeSteinerBinaryCeilingDivisionStep amount divisor count multiple =
      ceilingLoopPrefix amount divisor++ceilingLoopCandidate count multiple := by
  change ceilingLoopWord amount++ceilingLoopMark::(ceilingLoopWord divisor++ceilingLoopMark::ceilingLoopCandidate count multiple) =
    (ceilingLoopWord amount++ceilingLoopMark::(ceilingLoopWord divisor++[ceilingLoopMark]))++ceilingLoopCandidate count multiple
  simp only [List.append_assoc,List.cons_append,List.nil_append]

private theorem ceilingLoopPrefixLength (amount divisor : List Bool) :
    (ceilingLoopPrefix amount divisor).length = amount.length+divisor.length+2 := by
  simp only [ceilingLoopPrefix,encodeSteinerAlignmentWord,List.length_append,List.length_cons,List.length_map,List.length_nil]
  omega

private theorem ceilingLoopCandidateLength (count multiple : List Bool) :
    (ceilingLoopCandidate count multiple).length = count.length+multiple.length+2 :=
  ceilingLoopPrefixLength count multiple

private theorem ceilingLoopChildLength (amount divisor count multiple : List Bool) :
    (encodeSteinerBinaryCeilingDivisionStep amount divisor count multiple).length =
      amount.length+divisor.length+count.length+multiple.length+4 := by
  rw [ceilingLoopChildInput,List.length_append,ceilingLoopPrefixLength,ceilingLoopCandidateLength]
  omega

private abbrev CeilingLoopStep := steinerBinaryCeilingDivisionStepMachine
private instance : Fintype CeilingLoopStep.Λ := CeilingLoopStep.ΛFin
private instance : Fintype CeilingLoopStep.σ := CeilingLoopStep.σFin

private inductive CeilingLoopRead where
  | fuel | amount | divisor | finish
  deriving DecidableEq

private instance : Fintype CeilingLoopRead where
  elems := {.fuel,.amount,.divisor,.finish}
  complete := by intro p; cases p <;> simp

private inductive CeilingLoopMove where
  | copyPrefix | restorePrefix (advance : Bool) | parkOutput | feedOutput
  | dropRemainder | dropFuel | dropPrefix | returnAnswer
  deriving DecidableEq,Fintype

private inductive CeilingLoopLabel where
  | read (phase : CeilingLoopRead) | fuel | move (phase : CeilingLoopMove) | placeEnd | choose
  | step (label : CeilingLoopStep.Λ)
  deriving Fintype

private inductive CeilingLoopPort where
  | live | fuel | prefix | spare | temporary | answer
  deriving DecidableEq

private def ceilingLoopSlot : CeilingLoopPort → Fin 14
  | .live => 0
  | .fuel => 9
  | .prefix => 10
  | .spare => 11
  | .temporary => 12
  | .answer => 13

private abbrev CeilingLoopRegister := Option CeilingLoopSymbol × CeilingLoopStep.σ
private abbrev CeilingLoopCode := StackMachineTag.Program (Fin 14) CeilingLoopSymbol CeilingLoopLabel CeilingLoopRegister

private def ceilingLoopInitial : CeilingLoopRegister := (none,CeilingLoopStep.initialState)
private def ceilingLoopNext (label : CeilingLoopLabel) : CeilingLoopCode :=
  load (fun _ => ceilingLoopInitial) (goto fun _ => label)
private def ceilingLoopStop : CeilingLoopCode := load (fun _ => ceilingLoopInitial) halt
private def ceilingLoopPop (port : CeilingLoopPort) (rest : CeilingLoopCode) : CeilingLoopCode :=
  pop (ceilingLoopSlot port) (fun _ s => (s,CeilingLoopStep.initialState)) rest
private def ceilingLoopKeep (ports : List CeilingLoopPort) (rest : CeilingLoopCode) : CeilingLoopCode :=
  ports.foldr (fun port code => push (ceilingLoopSlot port) (fun r => r.1.getD ceilingLoopMark) code) rest
private def ceilingLoopStepStart : CeilingLoopLabel := .step CeilingLoopStep.main

private def ceilingLoopReadPort : CeilingLoopRead → CeilingLoopPort
  | .fuel => .fuel
  | .amount | .divisor => .prefix
  | .finish => .temporary
private def ceilingLoopKeepEnd : CeilingLoopRead → Bool
  | .amount | .divisor => true
  | _ => false
private def ceilingLoopAfterRead : CeilingLoopRead → CeilingLoopLabel
  | .fuel => .read .amount
  | .amount => .read .divisor
  | .divisor => .fuel
  | .finish => .move .dropRemainder

private def ceilingLoopSource : CeilingLoopMove → CeilingLoopPort
  | .copyPrefix | .dropPrefix => .prefix
  | .restorePrefix _ => .spare
  | .parkOutput | .dropRemainder => .live
  | .feedOutput | .returnAnswer => .temporary
  | .dropFuel => .fuel

private def ceilingLoopDestination : CeilingLoopMove → List CeilingLoopPort
  | .copyPrefix => [.live,.spare]
  | .restorePrefix _ => [.prefix]
  | .parkOutput => [.temporary]
  | .feedOutput => [.live]
  | .returnAnswer => [.answer]
  | .dropRemainder | .dropFuel | .dropPrefix => []

private def ceilingLoopAfter : CeilingLoopMove → Option CeilingLoopLabel
  | .copyPrefix => some ceilingLoopStepStart
  | .restorePrefix true => some (.move .parkOutput)
  | .restorePrefix false => some (.read .finish)
  | .parkOutput => some .placeEnd
  | .feedOutput => some .fuel
  | .dropRemainder => some (.move .dropFuel)
  | .dropFuel => some (.move .dropPrefix)
  | .dropPrefix => some (.move .returnAnswer)
  | .returnAnswer => none

private def ceilingLoopSlots : Fin 9 ↪ Fin 14 where
  toFun i := ⟨i.val,i.isLt.trans_le (by decide)⟩
  inj' := fun _ _ same => Fin.ext (congrArg (Fin.val : Fin 14 → ℕ) same)

private def ceilingLoopTag :
    StackMachineTag CeilingLoopSymbol CeilingLoopSymbol CeilingLoopStep.Λ CeilingLoopLabel
      CeilingLoopStep.σ CeilingLoopRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister r := (none,r)
  readRegister := Prod.snd
  writeLabel := .step
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def ceilingLoopProgram : CeilingLoopLabel → CeilingLoopCode
  | .read phase => ceilingLoopPop .live <|
      branch (fun r => r.1.isSome)
        (branch (fun r => decide (r.1 = some ceilingLoopMark))
          (if ceilingLoopKeepEnd phase then ceilingLoopKeep [ceilingLoopReadPort phase] (ceilingLoopNext (ceilingLoopAfterRead phase))
            else ceilingLoopNext (ceilingLoopAfterRead phase))
          (ceilingLoopKeep [ceilingLoopReadPort phase] (ceilingLoopNext (.read phase))))
        ceilingLoopStop
  | .fuel => ceilingLoopPop .fuel <|
      branch (fun r => r.1.isSome) (ceilingLoopNext (.move .copyPrefix)) (ceilingLoopNext (.read .finish))
  | .move phase => ceilingLoopPop (ceilingLoopSource phase) <|
      branch (fun r => r.1.isSome) (ceilingLoopKeep (ceilingLoopDestination phase) (ceilingLoopNext (.move phase)))
        ((ceilingLoopAfter phase).elim ceilingLoopStop ceilingLoopNext)
  | .placeEnd => push 0 (fun _ => ceilingLoopMark) (ceilingLoopNext (.move .feedOutput))
  | .choose => ceilingLoopPop .live <| branch (fun r => decide (r.1 = some (ceilingLoopFlag true)))
      (ceilingLoopNext (.move (.restorePrefix true))) (ceilingLoopNext (.move (.restorePrefix false)))
  | .step label => StackIndexEmbedding.statement ceilingLoopSlots (ceilingLoopTag.returningStatement .choose (CeilingLoopStep.m label))

/-- Execute the metered ceiling loop on four binary words with an explicit unary cap. -/
abbrev steinerBinaryCeilingDivisionLoopMachine : FinTM2 where
  K := Fin 14
  k₀ := 0
  k₁ := 13
  Γ _ := CeilingLoopSymbol
  Λ := CeilingLoopLabel
  main := .read .fuel
  σ := CeilingLoopRegister
  initialState := ceilingLoopInitial
  m := ceilingLoopProgram

@[ext]
private structure CeilingLoopWords where
  live : List CeilingLoopSymbol := []
  fuel : List CeilingLoopSymbol := []
  savedPrefix : List CeilingLoopSymbol := []
  spare : List CeilingLoopSymbol := []
  temporary : List CeilingLoopSymbol := []
  answer : List CeilingLoopSymbol := []

private def ceilingLoopGet (words : CeilingLoopWords) : CeilingLoopPort → List CeilingLoopSymbol
  | .live => words.live
  | .fuel => words.fuel
  | .prefix => words.savedPrefix
  | .spare => words.spare
  | .temporary => words.temporary
  | .answer => words.answer

private def ceilingLoopPut (words : CeilingLoopWords) (port : CeilingLoopPort) (data : List CeilingLoopSymbol) : CeilingLoopWords :=
  match port with
  | .live => {words with live := data}
  | .fuel => {words with fuel := data}
  | .prefix => {words with savedPrefix := data}
  | .spare => {words with spare := data}
  | .temporary => {words with temporary := data}
  | .answer => {words with answer := data}

private def ceilingLoopTapes (words : CeilingLoopWords) (i : Fin 14) : List CeilingLoopSymbol :=
  if i = 0 then words.live else if i = 9 then words.fuel else if i = 10 then words.savedPrefix
  else if i = 11 then words.spare else if i = 12 then words.temporary else if i = 13 then words.answer else []

private def ceilingLoopCfg (label : Option CeilingLoopLabel) (words : CeilingLoopWords) : steinerBinaryCeilingDivisionLoopMachine.Cfg :=
  ⟨label,ceilingLoopInitial,ceilingLoopTapes words⟩

private abbrev CeilingLoopRun (a b : steinerBinaryCeilingDivisionLoopMachine.Cfg) (time : ℕ) :=
  EvalsToInTime steinerBinaryCeilingDivisionLoopMachine.step a (some b) time

private def ceilingLoopOne {a b : steinerBinaryCeilingDivisionLoopMachine.Cfg}
    (step : steinerBinaryCeilingDivisionLoopMachine.step a = some b) : CeilingLoopRun a b 1 :=
  ⟨⟨1,step⟩,le_rfl⟩

private def ceilingLoopThen {a b c : steinerBinaryCeilingDivisionLoopMachine.Cfg} {x y : ℕ}
    (first : CeilingLoopRun a b x) (second : CeilingLoopRun b c y) : CeilingLoopRun a c (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ first second

private def ceilingLoopWithin {a b : steinerBinaryCeilingDivisionLoopMachine.Cfg} {x y : ℕ}
    (run : CeilingLoopRun a b x) (fits : x ≤ y) : CeilingLoopRun a b y := ⟨run.toEvalsTo,run.steps_le_m.trans fits⟩

private theorem ceilingLoopTapeRead (words : CeilingLoopWords) (port : CeilingLoopPort) :
    ceilingLoopTapes words (ceilingLoopSlot port) = ceilingLoopGet words port := by
  cases port <;> rfl

private theorem ceilingLoopTapeWrite (words : CeilingLoopWords) (port : CeilingLoopPort) (data : List CeilingLoopSymbol) :
    Function.update (ceilingLoopTapes words) (ceilingLoopSlot port) data =
      ceilingLoopTapes (ceilingLoopPut words port data) := by
  cases port <;> funext i <;> fin_cases i <;> rfl

private theorem ceilingLoopGetPut (words : CeilingLoopWords) (port read : CeilingLoopPort) (data : List CeilingLoopSymbol) :
    ceilingLoopGet (ceilingLoopPut words port data) read = if read = port then data else ceilingLoopGet words read := by
  cases port <;> cases read <;> rfl

private theorem ceilingLoopPutPut (words : CeilingLoopWords) (port : CeilingLoopPort)
    (first second : List CeilingLoopSymbol) :
    ceilingLoopPut (ceilingLoopPut words port first) port second = ceilingLoopPut words port second := by
  cases port <;> rfl

private theorem ceilingLoopWordsEq {a b : CeilingLoopWords} (equal : ∀ port, ceilingLoopGet a port = ceilingLoopGet b port) :
    a = b :=
  CeilingLoopWords.ext
    (equal .live) (equal .fuel) (equal .prefix) (equal .spare) (equal .temporary) (equal .answer)

private def ceilingLoopPrepend (ports : List CeilingLoopPort) (data : List CeilingLoopSymbol)
    (words : CeilingLoopWords) : CeilingLoopWords :=
  ports.foldl (fun ws port => ceilingLoopPut ws port (data++ceilingLoopGet ws port)) words

private theorem ceilingLoopPrependRead (ports : List CeilingLoopPort) (unique : ports.Nodup)
    (data : List CeilingLoopSymbol) (words : CeilingLoopWords) (port : CeilingLoopPort) :
    ceilingLoopGet (ceilingLoopPrepend ports data words) port =
      if port ∈ ports then data++ceilingLoopGet words port else ceilingLoopGet words port := by
  induction ports generalizing words with
  | nil => simp [ceilingLoopPrepend]
  | cons first rest ih =>
    let next := ceilingLoopPut words first (data++ceilingLoopGet words first)
    have separate := List.nodup_cons.mp unique
    change ceilingLoopGet (ceilingLoopPrepend rest data next) port =
      if port ∈ first::rest then data++ceilingLoopGet words port else ceilingLoopGet words port
    rw [ih separate.2,ceilingLoopGetPut]
    by_cases same : port = first
    · subst port; simp [separate.1]
    · simp [same,List.mem_cons]

private theorem ceilingLoopPrependEmpty (ports : List CeilingLoopPort) (unique : ports.Nodup) (words : CeilingLoopWords) :
    ceilingLoopPrepend ports [] words = words := by
  apply ceilingLoopWordsEq
  intro port
  simp only [ceilingLoopPrependRead ports unique,List.nil_append,ite_self]

private theorem ceilingLoopPrependAppend (ports : List CeilingLoopPort) (unique : ports.Nodup)
    (first second : List CeilingLoopSymbol) (words : CeilingLoopWords) :
    ceilingLoopPrepend ports first (ceilingLoopPrepend ports second words) = ceilingLoopPrepend ports (first++second) words := by
  apply ceilingLoopWordsEq
  intro port
  by_cases present : port ∈ ports <;> simp [ceilingLoopPrependRead ports unique,present,List.append_assoc]

private theorem ceilingLoopPrependWrite (ports : List CeilingLoopPort) (unique : ports.Nodup)
    (part : CeilingLoopPort) (apart : part ∉ ports) (prefixWord data : List CeilingLoopSymbol) (words : CeilingLoopWords) :
    ceilingLoopPrepend ports prefixWord (ceilingLoopPut words part data) =
      ceilingLoopPut (ceilingLoopPrepend ports prefixWord words) part data := by
  apply ceilingLoopWordsEq
  intro port
  by_cases same : port = part
  · subst port
    simp [ceilingLoopPrependRead ports unique,ceilingLoopGetPut,apart]
  · simp [ceilingLoopPrependRead ports unique,ceilingLoopGetPut,same]

private theorem ceilingLoopKeepStepAux (ports : List CeilingLoopPort) (symbol : CeilingLoopSymbol)
    (rest : CeilingLoopCode) (words : CeilingLoopWords) :
    TM2.stepAux (ceilingLoopKeep ports rest)
        (some symbol,CeilingLoopStep.initialState)
        (ceilingLoopTapes words) =
      TM2.stepAux rest
        (some symbol,CeilingLoopStep.initialState)
        (ceilingLoopTapes (ceilingLoopPrepend ports [symbol] words)) := by
  induction ports generalizing words with
  | nil => rfl
  | cons port ports ih =>
    change TM2.stepAux (ceilingLoopKeep ports rest) _ (Function.update (ceilingLoopTapes words) (ceilingLoopSlot port)
        (symbol::ceilingLoopTapes words (ceilingLoopSlot port))) = _
    rw [ceilingLoopTapeRead,ceilingLoopTapeWrite]
    exact ih _

private theorem ceilingLoopMoveUnique (part : CeilingLoopMove) : (ceilingLoopDestination part).Nodup := by
  cases part <;> decide +revert

private theorem ceilingLoopMoveApart (part : CeilingLoopMove) : ceilingLoopSource part ∉ ceilingLoopDestination part := by
  cases part <;> decide +revert

private theorem ceilingLoopMoveOne (part : CeilingLoopMove) (symbol : CeilingLoopSymbol) (tail : List CeilingLoopSymbol)
    (words : CeilingLoopWords) :
    steinerBinaryCeilingDivisionLoopMachine.step
      (ceilingLoopCfg (some (.move part)) (ceilingLoopPut words (ceilingLoopSource part) (symbol::tail))) =
      some (ceilingLoopCfg (some (.move part))
        (ceilingLoopPut (ceilingLoopPrepend (ceilingLoopDestination part) [symbol] words) (ceilingLoopSource part) tail)) := by
  change some (TM2.stepAux (ceilingLoopProgram (.move part)) ceilingLoopInitial
    (ceilingLoopTapes (ceilingLoopPut words (ceilingLoopSource part) (symbol::tail)))) = _
  simp only [ceilingLoopProgram,ceilingLoopPop,TM2.stepAux,ceilingLoopTapeRead,ceilingLoopGetPut,ite_true,
    List.head?_cons,List.tail_cons,Option.isSome_some,Bool.cond_true,ceilingLoopTapeWrite,ceilingLoopPutPut]
  rw [ceilingLoopKeepStepAux,ceilingLoopPrependWrite _ (ceilingLoopMoveUnique part) _ (ceilingLoopMoveApart part)]
  rfl

private theorem ceilingLoopMoveLast (part : CeilingLoopMove) (words : CeilingLoopWords) :
    steinerBinaryCeilingDivisionLoopMachine.step
      (ceilingLoopCfg (some (.move part)) (ceilingLoopPut words (ceilingLoopSource part) [])) =
      some (ceilingLoopCfg (ceilingLoopAfter part) (ceilingLoopPut words (ceilingLoopSource part) [])) := by
  change some (TM2.stepAux (ceilingLoopProgram (.move part)) ceilingLoopInitial
    (ceilingLoopTapes (ceilingLoopPut words (ceilingLoopSource part) []))) = _
  simp only [ceilingLoopProgram,ceilingLoopPop,TM2.stepAux,ceilingLoopTapeRead,ceilingLoopGetPut,ite_true,
    List.head?_nil,List.tail_nil,Option.isSome_none,Bool.cond_false,ceilingLoopTapeWrite,ceilingLoopPutPut]
  cases ceilingLoopAfter part <;> rfl

private def ceilingLoopMove (part : CeilingLoopMove) (word : List CeilingLoopSymbol) (words : CeilingLoopWords) :
    CeilingLoopRun (ceilingLoopCfg (some (.move part)) (ceilingLoopPut words (ceilingLoopSource part) word))
      (ceilingLoopCfg (ceilingLoopAfter part) (ceilingLoopPut
        (ceilingLoopPrepend (ceilingLoopDestination part) word.reverse words) (ceilingLoopSource part) [])) (word.length+1) := by
  induction word generalizing words with
  | nil =>
    rw [List.reverse_nil,ceilingLoopPrependEmpty _ (ceilingLoopMoveUnique part)]
    exact ceilingLoopOne (ceilingLoopMoveLast part words)
  | cons symbol word ih =>
    have first := ceilingLoopOne (ceilingLoopMoveOne part symbol word words)
    have all := ceilingLoopThen first (ih (ceilingLoopPrepend (ceilingLoopDestination part) [symbol] words))
    rw [ceilingLoopPrependAppend _ (ceilingLoopMoveUnique part)] at all
    simpa only [List.reverse_cons,List.length_cons,Nat.add_comm] using all

private theorem ceilingLoopInit (word : List CeilingLoopSymbol) :
    initList steinerBinaryCeilingDivisionLoopMachine word = ceilingLoopCfg (some (.read .fuel)) {live := word} := by
  apply congrArg (fun stk : Fin 14 → List CeilingLoopSymbol =>
    (⟨some (.read .fuel),ceilingLoopInitial,stk⟩ : steinerBinaryCeilingDivisionLoopMachine.Cfg))
  funext i
  simp [steinerBinaryCeilingDivisionLoopMachine,ceilingLoopTapes]

private theorem ceilingLoopHalt (word : List CeilingLoopSymbol) :
    haltList steinerBinaryCeilingDivisionLoopMachine word = ceilingLoopCfg none {answer := word} := by
  apply congrArg (fun stk : Fin 14 → List CeilingLoopSymbol =>
    (⟨none,ceilingLoopInitial,stk⟩ : steinerBinaryCeilingDivisionLoopMachine.Cfg))
  funext i
  fin_cases i <;> rfl

private theorem ceilingLoopWordSafe (word : List Bool) : ∀ s ∈ ceilingLoopWord word, s ≠ ceilingLoopMark := by
  intro s present
  obtain ⟨bit,_,rfl⟩ := List.mem_map.mp present
  intro same
  cases same

private theorem ceilingLoopReadApart (phase : CeilingLoopRead) : .live ∉ [ceilingLoopReadPort phase] := by
  cases phase <;> decide +revert

private theorem ceilingLoopScanOne (phase : CeilingLoopRead) (symbol : CeilingLoopSymbol) (tail : List CeilingLoopSymbol)
    (words : CeilingLoopWords) (different : symbol ≠ ceilingLoopMark) :
    steinerBinaryCeilingDivisionLoopMachine.step (ceilingLoopCfg (some (.read phase)) {words with live := symbol::tail}) =
      some (ceilingLoopCfg (some (.read phase))
        {ceilingLoopPrepend [ceilingLoopReadPort phase] [symbol] words with live := tail}) := by
  change some (TM2.stepAux (ceilingLoopProgram (.read phase)) ceilingLoopInitial
    (ceilingLoopTapes {words with live := symbol::tail})) = _
  simp only [ceilingLoopProgram,ceilingLoopPop,TM2.stepAux,ceilingLoopTapeRead,ceilingLoopGet,ceilingLoopTapeWrite,
    ceilingLoopPut,List.head?_cons,List.tail_cons,Option.isSome_some,Bool.cond_true,Option.some.injEq,different,
    decide_false,Bool.cond_false]
  rw [ceilingLoopKeepStepAux]
  change some (TM2.stepAux (ceilingLoopNext (.read phase)) _ (ceilingLoopTapes
    (ceilingLoopPrepend [ceilingLoopReadPort phase] [symbol] (ceilingLoopPut words .live tail)))) = _
  rw [ceilingLoopPrependWrite _ (by simp) _ (ceilingLoopReadApart phase)]
  rfl

private def ceilingLoopKeptMarker (phase : CeilingLoopRead) : List CeilingLoopSymbol :=
  if ceilingLoopKeepEnd phase then [ceilingLoopMark] else []

private theorem ceilingLoopScanEnd (phase : CeilingLoopRead) (tail : List CeilingLoopSymbol) (words : CeilingLoopWords) :
    steinerBinaryCeilingDivisionLoopMachine.step (ceilingLoopCfg (some (.read phase)) {words with live := ceilingLoopMark::tail}) =
      some (ceilingLoopCfg (some (ceilingLoopAfterRead phase))
        {ceilingLoopPrepend [ceilingLoopReadPort phase] (ceilingLoopKeptMarker phase) words with live := tail}) := by
  change some (TM2.stepAux (ceilingLoopProgram (.read phase)) ceilingLoopInitial
    (ceilingLoopTapes {words with live := ceilingLoopMark::tail})) = _
  simp only [ceilingLoopProgram,ceilingLoopPop,TM2.stepAux,ceilingLoopTapeRead,ceilingLoopGet,ceilingLoopTapeWrite,
    ceilingLoopPut,List.head?_cons,List.tail_cons,Option.isSome_some,Bool.cond_true,decide_true,ceilingLoopKeptMarker]
  cases ceilingLoopKeepEnd phase with
  | false =>
    have noCopy : ceilingLoopPrepend [ceilingLoopReadPort phase] [] words = words :=
      ceilingLoopPrependEmpty _ (by simp) _
    simp only [Bool.false_eq_true,ite_false,noCopy]
    rfl
  | true =>
    simp only [ite_true]
    rw [ceilingLoopKeepStepAux]
    change some (TM2.stepAux (ceilingLoopNext (ceilingLoopAfterRead phase)) _ (ceilingLoopTapes
      (ceilingLoopPrepend [ceilingLoopReadPort phase] [ceilingLoopMark] (ceilingLoopPut words .live tail)))) = _
    rw [ceilingLoopPrependWrite _ (by simp) _ (ceilingLoopReadApart phase)]
    rfl

private def ceilingLoopScan (phase : CeilingLoopRead) (word tail : List CeilingLoopSymbol) (words : CeilingLoopWords)
    (safe : ∀ s ∈ word, s ≠ ceilingLoopMark) :
    CeilingLoopRun (ceilingLoopCfg (some (.read phase)) {words with live := word++ceilingLoopMark::tail})
      (ceilingLoopCfg (some (ceilingLoopAfterRead phase))
        {ceilingLoopPrepend [ceilingLoopReadPort phase] (ceilingLoopKeptMarker phase++word.reverse) words with live := tail})
      (word.length+1) := by
  induction word generalizing words with
  | nil =>
    rw [List.reverse_nil,List.append_nil]
    exact ceilingLoopOne (ceilingLoopScanEnd phase tail words)
  | cons symbol word ih =>
    have first := ceilingLoopOne (ceilingLoopScanOne phase symbol (word++ceilingLoopMark::tail) words
      (safe symbol List.mem_cons_self))
    have later := ih (ceilingLoopPrepend [ceilingLoopReadPort phase] [symbol] words)
      (fun s present => safe s (List.mem_cons_of_mem _ present))
    have run := ceilingLoopThen first later
    rw [ceilingLoopPrependAppend _ (by simp)] at run
    simpa only [List.reverse_cons,List.cons_append,List.append_assoc,List.length_cons,Nat.add_comm,Nat.add_assoc,Nat.add_left_comm]
      using run

private def ceilingLoopPrepare (amount divisor count multiple : List Bool) (fuel : ℕ) :
    CeilingLoopRun (initList steinerBinaryCeilingDivisionLoopMachine
      (encodeSteinerBinaryCeilingDivisionLoop amount divisor count multiple fuel))
      (ceilingLoopCfg (some .fuel) {
        live := ceilingLoopCandidate count multiple
        fuel := List.replicate fuel ceilingLoopTally
        savedPrefix := (ceilingLoopPrefix amount divisor).reverse })
      (fuel+amount.length+divisor.length+3) := by
  let A := ceilingLoopWord amount
  let D := ceilingLoopWord divisor
  let C := ceilingLoopCandidate count multiple
  let F := List.replicate fuel ceilingLoopTally
  have fuelSafe : ∀ s ∈ F, s ≠ ceilingLoopMark := by
    intro s present
    obtain ⟨_,rfl⟩ := List.mem_replicate.mp present
    decide
  have fuelRun := ceilingLoopScan .fuel F (A++ceilingLoopMark::(D++ceilingLoopMark::C)) {} fuelSafe
  have amountRun := ceilingLoopScan .amount A (D++ceilingLoopMark::C) {fuel := F} (ceilingLoopWordSafe amount)
  have divisorRun := ceilingLoopScan .divisor D C {fuel := F,savedPrefix := ceilingLoopMark::A.reverse}
    (ceilingLoopWordSafe divisor)
  simp only [ceilingLoopReadPort,ceilingLoopAfterRead,ceilingLoopKeptMarker,ceilingLoopKeepEnd,Bool.false_eq_true,ite_false,
    ite_true,ceilingLoopPrepend,ceilingLoopPut,ceilingLoopGet,List.foldl_cons,List.foldl_nil,List.nil_append,List.append_nil,
    List.reverse_replicate,List.singleton_append,F] at fuelRun amountRun divisorRun
  have run := ceilingLoopThen (ceilingLoopThen fuelRun amountRun) divisorRun
  rw [ceilingLoopInit]
  have inputShape : encodeSteinerBinaryCeilingDivisionLoop amount divisor count multiple fuel =
      F++ceilingLoopMark::(A++ceilingLoopMark::(D++ceilingLoopMark::C)) := rfl
  rw [inputShape]
  have prefixShape : (ceilingLoopPrefix amount divisor).reverse =
      ceilingLoopMark::(D.reverse++ceilingLoopMark::A.reverse) := by
    change (A++ceilingLoopMark::(D++[ceilingLoopMark])).reverse = _
    simp only [List.reverse_append,List.reverse_cons,List.reverse_nil,List.append_assoc,List.cons_append,List.nil_append]
  rw [prefixShape]
  apply ceilingLoopWithin run
  simp only [A,D,encodeSteinerAlignmentWord,List.length_map,List.length_replicate]
  omega

private theorem ceilingLoopFuelStep (word fuel header : List CeilingLoopSymbol) :
    steinerBinaryCeilingDivisionLoopMachine.step
      (ceilingLoopCfg (some .fuel) {live := word,fuel := fuel,savedPrefix := header}) =
      some (ceilingLoopCfg (some (if fuel.isEmpty then .read .finish else .move .copyPrefix))
        {live := word,fuel := fuel.tail,savedPrefix := header}) := by
  cases fuel with
  | nil =>
    change some (⟨some (.read .finish),ceilingLoopInitial,Function.update
      (ceilingLoopTapes {live := word,savedPrefix := header}) (ceilingLoopSlot .fuel) []⟩ :
        steinerBinaryCeilingDivisionLoopMachine.Cfg) = _
    rw [ceilingLoopTapeWrite]
    rfl
  | cons bit rest =>
    change some (⟨some (.move .copyPrefix),ceilingLoopInitial,Function.update
      (ceilingLoopTapes {live := word,fuel := bit::rest,savedPrefix := header}) (ceilingLoopSlot .fuel) rest⟩ :
        steinerBinaryCeilingDivisionLoopMachine.Cfg) = _
    rw [ceilingLoopTapeWrite]
    rfl

private theorem ceilingLoopChosen (pass : Bool) (data fuel header : List CeilingLoopSymbol) :
    steinerBinaryCeilingDivisionLoopMachine.step (ceilingLoopCfg (some .choose) {
        live := ceilingLoopFlag pass::data
        fuel := fuel
        spare := header }) =
      some (ceilingLoopCfg (some (.move (.restorePrefix pass))) {live := data,fuel := fuel,spare := header}) := by
  cases pass <;> (
    change some (⟨some (.move (.restorePrefix _)),ceilingLoopInitial,Function.update
      (ceilingLoopTapes {live := ceilingLoopFlag _::data,fuel := fuel,spare := header}) (ceilingLoopSlot .live) data⟩ :
        steinerBinaryCeilingDivisionLoopMachine.Cfg) = _
    rw [ceilingLoopTapeWrite]
    rfl)

private theorem ceilingLoopChildUnused (fuel header : List CeilingLoopSymbol) (i : Fin 14) (below : i.val < 9) :
    ceilingLoopTapes {fuel := fuel,spare := header} i = [] := by
  have separate (j : Fin 14) (above : 9 ≤ j.val) : i ≠ j := by
    intro same
    subst j
    omega
  simp [ceilingLoopTapes,separate 9 (by decide),separate 11 (by decide)]

private theorem ceilingLoopChildBoundary (fuel header data : List CeilingLoopSymbol) (cfg : CeilingLoopStep.Cfg)
    (label : CeilingLoopLabel) (atLabel : (ceilingLoopTag.returningConfiguration .choose cfg).l = some label)
    (atRegister : ceilingLoopTag.writeRegister cfg.var = ceilingLoopInitial)
    (atTapes : ∀ i, cfg.stk i = if i = 0 then data else []) :
    StackIndexEmbedding.mountedReturn ceilingLoopSlots ceilingLoopTag .choose (ceilingLoopTapes {fuel := fuel,spare := header}) cfg =
      ceilingLoopCfg (some label) {live := data,fuel := fuel,spare := header} := by
  rw [StackIndexEmbedding.mountedReturn_singleton ceilingLoopSlots ceilingLoopTag .choose _
    (fun i => ceilingLoopChildUnused fuel header _ i.isLt) rfl cfg 0 data label _ atLabel atRegister atTapes]
  change (⟨some label,ceilingLoopInitial,Function.update (ceilingLoopTapes {fuel := fuel,spare := header})
    (ceilingLoopSlot .live) data⟩ : steinerBinaryCeilingDivisionLoopMachine.Cfg) = _
  rw [ceilingLoopTapeWrite]
  rfl

private noncomputable def ceilingLoopRunChild (fuel header : List CeilingLoopSymbol)
    {input output : List CeilingLoopSymbol} {time : ℕ} (run : TM2OutputsInTime CeilingLoopStep input (some output) time) :
    CeilingLoopRun (ceilingLoopCfg (some ceilingLoopStepStart) {live := input,fuel := fuel,spare := header})
      (ceilingLoopCfg (some .choose) {live := output,fuel := fuel,spare := header}) time := by
  have first := ceilingLoopChildBoundary fuel header input (initList CeilingLoopStep input) ceilingLoopStepStart rfl rfl (fun _ => rfl)
  have last := ceilingLoopChildBoundary fuel header output (haltList CeilingLoopStep output) .choose rfl rfl (fun _ => rfl)
  have routed := StackIndexEmbedding.mountedReturn_run ceilingLoopSlots ceilingLoopTag .choose
    (ceilingLoopTapes {fuel := fuel,spare := header}) (base := CeilingLoopStep.m) (host := ceilingLoopProgram) (fun _ => rfl) run
  rw [first,last] at routed
  exact routed

private def ceilingLoopRawResult (count multiple : List Bool) : List CeilingLoopSymbol :=
  ceilingLoopWord count++ceilingLoopMark::ceilingLoopWord multiple

private def ceilingLoopAfterCandidate (pass : Bool) : CeilingLoopLabel :=
  if pass then .move .parkOutput else .read .finish

private noncomputable def ceilingLoopCallCandidate (amount divisor count multiple : List Bool) (fuel : ℕ) :
    let next := steinerBinaryCeilingDivisionStep amount divisor count multiple
    let P := ceilingLoopPrefix amount divisor
    CeilingLoopRun (ceilingLoopCfg (some .fuel) {
        live := ceilingLoopCandidate count multiple
        fuel := List.replicate (fuel+1) ceilingLoopTally
        savedPrefix := P.reverse })
      (ceilingLoopCfg (some (ceilingLoopAfterCandidate next.1)) {
        live := ceilingLoopRawResult next.2.1 next.2.2
        fuel := List.replicate fuel ceilingLoopTally
        savedPrefix := P.reverse })
      (18*(encodeSteinerBinaryCeilingDivisionStep amount divisor count multiple).length+2*P.length+4) := by
  let P := ceilingLoopPrefix amount divisor
  let C := ceilingLoopCandidate count multiple
  let F := List.replicate fuel ceilingLoopTally
  let next := steinerBinaryCeilingDivisionStep amount divisor count multiple
  let R := ceilingLoopRawResult next.2.1 next.2.2
  let I := encodeSteinerBinaryCeilingDivisionStep amount divisor count multiple
  have meter := ceilingLoopOne (ceilingLoopFuelStep C (ceilingLoopTally::F) P.reverse)
  have feed := ceilingLoopMove .copyPrefix P.reverse {live := C,fuel := F}
  have run := ceilingLoopRunChild F P (steinerBinaryCeilingDivisionStepMachine_run amount divisor count multiple)
  have choose := ceilingLoopOne (ceilingLoopChosen next.1 R F P)
  have restore := ceilingLoopMove (.restorePrefix next.1) P {live := R,fuel := F}
  have phase : ceilingLoopAfter (.restorePrefix next.1) = some (ceilingLoopAfterCandidate next.1) := by
    cases next.1 <;> rfl
  simp only [ceilingLoopSource,ceilingLoopDestination,ceilingLoopAfter,ceilingLoopPrepend,ceilingLoopGet,ceilingLoopPut,
    List.foldl_cons,List.foldl_nil,List.append_nil,List.reverse_reverse,List.length_reverse] at feed
  rw [phase] at restore
  simp only [ceilingLoopSource,ceilingLoopDestination,ceilingLoopPrepend,ceilingLoopGet,ceilingLoopPut,
    List.foldl_cons,List.foldl_nil,List.append_nil] at restore
  have inputShape : I = P++C := ceilingLoopChildInput amount divisor count multiple
  have outputShape : steinerBinaryCeilingDivisionStepAnswer amount divisor count multiple = ceilingLoopFlag next.1::R :=
    steinerBinaryCeilingDivisionStepAnswer_fields amount divisor count multiple
  change CeilingLoopRun (ceilingLoopCfg (some ceilingLoopStepStart) {live := I,fuel := F,spare := P})
    (ceilingLoopCfg (some .choose) {
      live := steinerBinaryCeilingDivisionStepAnswer amount divisor count multiple
      fuel := F
      spare := P }) (18*I.length) at run
  rw [inputShape,outputShape] at run
  have all := ceilingLoopThen (ceilingLoopThen (ceilingLoopThen (ceilingLoopThen meter feed) run) choose) restore
  apply ceilingLoopWithin all
  change _ ≤ 18*I.length+2*P.length+4
  rw [← inputShape]
  omega

private theorem ceilingLoopPlaceEnd (fuel saved data : List CeilingLoopSymbol) :
    steinerBinaryCeilingDivisionLoopMachine.step (ceilingLoopCfg (some .placeEnd) {
        fuel := fuel
        savedPrefix := saved
        temporary := data }) =
      some (ceilingLoopCfg (some (.move .feedOutput)) {
        live := [ceilingLoopMark]
        fuel := fuel
        savedPrefix := saved
        temporary := data }) := by
  change some (⟨some (.move .feedOutput),ceilingLoopInitial,Function.update
    (ceilingLoopTapes {fuel := fuel,savedPrefix := saved,temporary := data}) (ceilingLoopSlot .live) [ceilingLoopMark]⟩ :
      steinerBinaryCeilingDivisionLoopMachine.Cfg) = _
  rw [ceilingLoopTapeWrite]
  rfl

private def ceilingLoopReassemble (data fuel saved : List CeilingLoopSymbol) :
    CeilingLoopRun (ceilingLoopCfg (some (.move .parkOutput)) {live := data,fuel := fuel,savedPrefix := saved})
      (ceilingLoopCfg (some .fuel) {live := data++[ceilingLoopMark],fuel := fuel,savedPrefix := saved}) (2*data.length+3) := by
  have first := ceilingLoopMove .parkOutput data {fuel := fuel,savedPrefix := saved}
  have mark := ceilingLoopOne (ceilingLoopPlaceEnd fuel saved data.reverse)
  have restore := ceilingLoopMove .feedOutput data.reverse {live := [ceilingLoopMark],fuel := fuel,savedPrefix := saved}
  simp only [ceilingLoopSource,ceilingLoopDestination,ceilingLoopAfter,ceilingLoopPrepend,ceilingLoopGet,ceilingLoopPut,
    List.foldl_cons,List.foldl_nil,List.append_nil,List.reverse_reverse,List.length_reverse] at first restore
  apply ceilingLoopWithin (ceilingLoopThen (ceilingLoopThen first mark) restore)
  omega

private def ceilingLoopFinish (count : List Bool) (remainder fuel saved : List CeilingLoopSymbol) :
    let W := ceilingLoopWord count
    CeilingLoopRun (ceilingLoopCfg (some (.read .finish)) {live := W++ceilingLoopMark::remainder,fuel := fuel,savedPrefix := saved})
      (haltList steinerBinaryCeilingDivisionLoopMachine W) (2*count.length+remainder.length+fuel.length+saved.length+5) := by
  let W := ceilingLoopWord count
  have take := ceilingLoopScan .finish W remainder {fuel := fuel,savedPrefix := saved} (ceilingLoopWordSafe count)
  have clearMultiple := ceilingLoopMove .dropRemainder remainder {fuel := fuel,savedPrefix := saved,temporary := W.reverse}
  have clearFuel := ceilingLoopMove .dropFuel fuel {savedPrefix := saved,temporary := W.reverse}
  have clearPrefix := ceilingLoopMove .dropPrefix saved {temporary := W.reverse}
  have restore := ceilingLoopMove .returnAnswer W.reverse {}
  simp only [ceilingLoopReadPort,ceilingLoopAfterRead,ceilingLoopKeptMarker,ceilingLoopKeepEnd,Bool.false_eq_true,ite_false,
    ceilingLoopPrepend,ceilingLoopPut,ceilingLoopGet,List.foldl_cons,List.foldl_nil,List.nil_append,List.append_nil] at take
  simp only [ceilingLoopSource,ceilingLoopDestination,ceilingLoopAfter,ceilingLoopPrepend,ceilingLoopGet,ceilingLoopPut,
    List.foldl_cons,List.foldl_nil,List.append_nil,List.reverse_reverse,List.length_reverse] at clearMultiple clearFuel clearPrefix restore
  change CeilingLoopRun (ceilingLoopCfg (some (.read .finish)) {live := W++ceilingLoopMark::remainder,fuel := fuel,savedPrefix := saved})
    (haltList steinerBinaryCeilingDivisionLoopMachine W) (2*count.length+remainder.length+fuel.length+saved.length+5)
  rw [ceilingLoopHalt]
  apply ceilingLoopWithin (ceilingLoopThen (ceilingLoopThen (ceilingLoopThen (ceilingLoopThen take clearMultiple) clearFuel)
    clearPrefix) restore)
  simp only [W,encodeSteinerAlignmentWord,List.length_map]
  omega

private theorem ceilingLoopRawLength (count multiple : List Bool) :
    (ceilingLoopRawResult count multiple).length = count.length+multiple.length+1 := by
  simp only [ceilingLoopRawResult,encodeSteinerAlignmentWord,List.length_map,List.length_append,List.length_cons]
  omega

private def ceilingLoopReserve (amount divisor count multiple : List Bool) (fuel : ℕ) : ℕ :=
  (encodeSteinerBinaryCeilingDivisionStep amount divisor count multiple).length+fuel*(divisor.length+2)

private noncomputable def ceilingLoopRunFrom (amount divisor count multiple : List Bool) (fuel limit : ℕ)
    (fits : ceilingLoopReserve amount divisor count multiple fuel ≤ limit) (fuelFits : fuel ≤ limit) :
    CeilingLoopRun (ceilingLoopCfg (some .fuel) {
        live := ceilingLoopCandidate count multiple
        fuel := List.replicate fuel ceilingLoopTally
        savedPrefix := (ceilingLoopPrefix amount divisor).reverse })
      (haltList steinerBinaryCeilingDivisionLoopMachine
        (steinerBinaryCeilingDivisionLoopAnswer amount divisor count multiple fuel)) ((fuel+1)*(26*limit+12)) := by
  induction fuel generalizing count multiple with
  | zero =>
    let P := ceilingLoopPrefix amount divisor
    let C := ceilingLoopCandidate count multiple
    have noFuel := ceilingLoopOne (ceilingLoopFuelStep C [] P.reverse)
    have finish := ceilingLoopFinish count (ceilingLoopWord multiple++[ceilingLoopMark]) [] P.reverse
    have all := ceilingLoopThen noFuel finish
    change CeilingLoopRun _ (haltList steinerBinaryCeilingDivisionLoopMachine (ceilingLoopWord count)) (1*(26*limit+12))
    apply ceilingLoopWithin all
    have size := ceilingLoopChildLength amount divisor count multiple
    have archived := ceilingLoopPrefixLength amount divisor
    change (encodeSteinerBinaryCeilingDivisionStep amount divisor count multiple).length+0*(divisor.length+2) ≤ limit at fits
    simp only [P,archived,encodeSteinerAlignmentWord,List.length_append,List.length_map,List.length_singleton,
      List.length_nil,List.length_reverse,Nat.one_mul]
    omega
  | succ fuel ih =>
    let next := steinerBinaryCeilingDivisionStep amount divisor count multiple
    let P := ceilingLoopPrefix amount divisor
    let R := ceilingLoopRawResult next.2.1 next.2.2
    let I := encodeSteinerBinaryCeilingDivisionStep amount divisor count multiple
    let J := encodeSteinerBinaryCeilingDivisionStep amount divisor next.2.1 next.2.2
    let F := List.replicate fuel ceilingLoopTally
    have prepared := ceilingLoopCallCandidate amount divisor count multiple fuel
    change I.length+(fuel+1)*(divisor.length+2) ≤ limit at fits
    have paired : next.2.1.length ≤ count.length+1 ∧ next.2.2.length ≤ multiple.length+divisor.length+1 :=
      steinerBinaryCeilingDivisionStep_length amount divisor count multiple
    have iSize : I.length = amount.length+divisor.length+count.length+multiple.length+4 :=
      ceilingLoopChildLength amount divisor count multiple
    have jSize : J.length = amount.length+divisor.length+next.2.1.length+next.2.2.length+4 :=
      ceilingLoopChildLength amount divisor next.2.1 next.2.2
    have rSize : R.length = next.2.1.length+next.2.2.length+1 := ceilingLoopRawLength next.2.1 next.2.2
    have pSize : P.length = amount.length+divisor.length+2 := ceilingLoopPrefixLength amount divisor
    have clocks : I.length ≤ limit ∧ P.length ≤ limit ∧ R.length+1 ≤ limit := by omega
    have lessFuel : fuel ≤ limit := by omega
    have value :
        (binaryCeilingDivLoopWithWork amount divisor (fuel+1) count multiple).1 =
          if next.1 then (binaryCeilingDivLoopWithWork amount divisor fuel next.2.1 next.2.2).1 else next.2.1 :=
      steinerBinaryCeilingDivisionStep_metered amount divisor count multiple fuel
    by_cases advanced : next.1
    · have room : ceilingLoopReserve amount divisor next.2.1 next.2.2 fuel ≤ limit := by
        change J.length+fuel*(divisor.length+2) ≤ limit
        rw [Nat.add_mul,Nat.one_mul] at fits
        omega
      have rebuilt := ceilingLoopReassemble R F P.reverse
      have fullFrame : R++[ceilingLoopMark] = ceilingLoopCandidate next.2.1 next.2.2 := by
        simp only [R,ceilingLoopRawResult,ceilingLoopCandidate,List.append_assoc,List.cons_append]
      have reused := ih next.2.1 next.2.2 room lessFuel
      change CeilingLoopRun (ceilingLoopCfg (some .fuel) {
          live := ceilingLoopCandidate count multiple
          fuel := List.replicate (fuel+1) ceilingLoopTally
          savedPrefix := P.reverse })
        (ceilingLoopCfg (some (ceilingLoopAfterCandidate next.1)) {live := R,fuel := F,savedPrefix := P.reverse})
        (18*I.length+2*P.length+4) at prepared
      simp only [ceilingLoopAfterCandidate,advanced,ite_true] at prepared
      rw [fullFrame] at rebuilt
      simp only [advanced,ite_true] at value
      rw [steinerBinaryCeilingDivisionLoopAnswer,value]
      have all := ceilingLoopThen (ceilingLoopThen prepared rebuilt) reused
      apply ceilingLoopWithin all
      rw [Nat.add_mul (fuel+1) 1,Nat.one_mul]
      omega
    · have finish := ceilingLoopFinish next.2.1 (ceilingLoopWord next.2.2) F P.reverse
      change CeilingLoopRun (ceilingLoopCfg (some .fuel) {
          live := ceilingLoopCandidate count multiple
          fuel := List.replicate (fuel+1) ceilingLoopTally
          savedPrefix := P.reverse })
        (ceilingLoopCfg (some (ceilingLoopAfterCandidate next.1)) {live := R,fuel := F,savedPrefix := P.reverse})
        (18*I.length+2*P.length+4) at prepared
      simp only [ceilingLoopAfterCandidate,advanced] at prepared
      simp only [advanced] at value
      rw [steinerBinaryCeilingDivisionLoopAnswer,value]
      apply ceilingLoopWithin (ceilingLoopThen prepared finish)
      simp only [F,List.length_replicate,List.length_reverse,encodeSteinerAlignmentWord,List.length_map]
      have paid : 18*I.length+2*P.length+4+(2*next.2.1.length+next.2.2.length+fuel+P.length+5) ≤
          26*limit+12 := by omega
      exact paid.trans (by
        simpa only [Nat.one_mul] using Nat.mul_le_mul_right (26*limit+12) (show 1 ≤ (fuel+1)+1 by omega))

/-- The remaining fuel pays for linear growth of the candidate words before any iteration. -/
def steinerBinaryCeilingDivisionLoopTime (size : ℕ) : ℕ :=
  let room := size+size*(size+2)
  size+(size+1)*(26*room+12)

/-- The native machine returns the exact capped quotient using polynomially many transitions. -/
noncomputable def steinerBinaryCeilingDivisionLoopMachine_run (amount divisor count multiple : List Bool) (fuel : ℕ) :
    let input := encodeSteinerBinaryCeilingDivisionLoop amount divisor count multiple fuel
    TM2OutputsInTime steinerBinaryCeilingDivisionLoopMachine input
      (some (steinerBinaryCeilingDivisionLoopAnswer amount divisor count multiple fuel))
      (steinerBinaryCeilingDivisionLoopTime input.length) := by
  let I := encodeSteinerBinaryCeilingDivisionStep amount divisor count multiple
  let X := (encodeSteinerBinaryCeilingDivisionLoop amount divisor count multiple fuel).length
  let Y := X+X*(X+2)
  have xSize : X = I.length+fuel+1 := by
    change (List.replicate fuel ceilingLoopTally++ceilingLoopMark::I).length = _
    simp only [List.length_append,List.length_cons,List.length_replicate]
    omega
  have iSize : I.length = amount.length+divisor.length+count.length+multiple.length+4 :=
    ceilingLoopChildLength amount divisor count multiple
  have fuelFits : fuel ≤ X := by omega
  have childFits : I.length ≤ X := by omega
  have grows := Nat.mul_le_mul fuelFits (show divisor.length+2 ≤ X+2 by omega)
  have reserve : ceilingLoopReserve amount divisor count multiple fuel ≤ Y := Nat.add_le_add childFits grows
  have below : X ≤ Y := Nat.le_add_right _ _
  have opening := ceilingLoopPrepare amount divisor count multiple fuel
  have run := ceilingLoopThen opening (ceilingLoopRunFrom amount divisor count multiple fuel Y reserve (fuelFits.trans below))
  have loopFits : (fuel+1)*(26*Y+12) ≤ (X+1)*(26*Y+12) :=
    Nat.mul_le_mul_right (26*Y+12) (Nat.succ_le_succ fuelFits)
  apply ceilingLoopWithin run
  change fuel+amount.length+divisor.length+3+(fuel+1)*(26*Y+12) ≤ X+(X+1)*(26*Y+12)
  exact Nat.add_le_add (by omega) loopFits

/-- The native clipped quotient decodes to the paper's rounded weighted capacity up to the supply cap. -/
theorem steinerBinaryCeilingDivisionLoopAnswer_weighted (cost : List Bool) (row : BinaryWeightedLoad) (charge supply : ℕ)
    (positive : 0 < binaryWordValue cost) (encoded : row.Encodes (binaryWordValue cost) charge) :
    ∃ word : List Bool, steinerBinaryCeilingDivisionLoopAnswer row.amount cost [] [] supply = encodeSteinerAlignmentWord word ∧
      binaryWordValue word = min supply (roundedWeightedCapacity (binaryWordValue cost) charge) ∧ word.length ≤ supply := by
  obtain ⟨value,length,_⟩ := binaryClippedWeightedCapacityWithWork_spec cost row charge supply positive encoded
  exact ⟨(binaryClippedWeightedCapacityWithWork cost row supply).1,rfl,value,length⟩

/-- A single polynomial bounds the native clipped division over its supplied words and unary cap. -/
noncomputable def steinerBinaryCeilingDivisionLoopMachine_polytime :
    TM2ComputableInPolyTime
      (fun request : List Bool × List Bool × List Bool × List Bool × ℕ =>
        encodeSteinerBinaryCeilingDivisionLoop request.1 request.2.1 request.2.2.1 request.2.2.2.1 request.2.2.2.2)
      id (fun request => steinerBinaryCeilingDivisionLoopAnswer request.1 request.2.1 request.2.2.1 request.2.2.2.1 request.2.2.2.2) where
  tm := steinerBinaryCeilingDivisionLoopMachine
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time :=
    let x : Polynomial ℕ := Polynomial.X
    x+(x+Polynomial.C 1)*(Polynomial.C 26*(x+x*(x+Polynomial.C 2))+Polynomial.C 12)
  outputsFun request := by
    simpa only [Equiv.refl,id_eq,List.map_id_fun,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X,
      steinerBinaryCeilingDivisionLoopTime] using steinerBinaryCeilingDivisionLoopMachine_run request.1 request.2.1
        request.2.2.1 request.2.2.2.1 request.2.2.2.2

end OnlineReachabilityPreservers
