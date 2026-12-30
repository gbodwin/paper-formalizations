import OnlineReachabilityPreservers.SteinerBinaryPowerCandidateMachine
import OnlineReachabilityPreservers.SteinerThinBitRoundingWork

/-! Drop exactly the requested low bits while limiting the scan to the input word. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

/-- The bit-metered shift preserves the exact high-bit suffix, including its padding. -/
theorem binaryShiftRightWithWork_eq_drop (shift word : List Bool) :
    (binaryShiftRightWithWork shift word).1 = word.drop (binaryWordValue shift) := by
  induction word generalizing shift with
  | nil => simp [binaryShiftRightWithWork]
  | cons bit tail ih =>
    have zero := (binaryZeroWithWork_spec shift).1
    rw [binaryShiftRightWithWork,zero]
    by_cases empty : binaryWordValue shift = 0
    · simp [empty]
    · simp only [empty,decide_false,Bool.false_eq_true,ite_false,ih]
      have oneLess := (binaryDecrementWithWork_spec shift).2.2 (Nat.pos_of_ne_zero empty)
      rw [← oneLess,List.drop_succ_cons]

/-- The shift count and the sample word are both binary and supplied least-significant bit first. -/
def encodeSteinerBinaryShiftRight (shift word : List Bool) : List (Option Bool) :=
  encodeSteinerBinaryPowerCandidate shift word

/-- The native answer is the actual suffix of the original bit word. -/
def steinerBinaryShiftRightAnswer (shift word : List Bool) : List (Option Bool) :=
  (word.drop (binaryWordValue shift)).map some

theorem steinerBinaryShiftRightAnswer_binary (shift word : List Bool) :
    steinerBinaryShiftRightAnswer shift word = (binaryShiftRightWithWork shift word).1.map some := by
  rw [binaryShiftRightWithWork_eq_drop]
  rfl

private theorem shiftRightMaskPresent (shift word : List Bool) (fits : binaryWordValue shift < word.length) :
    steinerBinaryPowerCandidateAnswer shift word =
      none::(List.replicate (binaryWordValue shift) (some false)++[some true]) := by
  unfold steinerBinaryPowerCandidateAnswer
  rw [steinerBinaryPowerTwoCandidate,ite_eq_left fits]
  change none::((List.replicate (binaryWordValue shift) false++[true]).map some) = _
  simp only [List.map_append,List.map_replicate,List.map_cons,List.map_nil]

private theorem shiftRightMaskAbsent (shift word : List Bool) (outside : word.length ≤ binaryWordValue shift) :
    steinerBinaryPowerCandidateAnswer shift word = [] := by
  unfold steinerBinaryPowerCandidateAnswer
  rw [steinerBinaryPowerTwoCandidate,ite_eq_right (Nat.not_lt_of_ge outside)]
  rfl

private abbrev ShiftRightSymbol := Option Bool
private abbrev ShiftRightChild := steinerBinaryPowerCandidateMachine
private instance : Fintype ShiftRightChild.Λ := ShiftRightChild.ΛFin
private instance : Fintype ShiftRightChild.σ := ShiftRightChild.σFin

private inductive ShiftRightMove where
  | archiveWord | feedWord | feedShift | restoreWord | dropWord
  deriving DecidableEq

private instance : Fintype ShiftRightMove where
  elems := {.archiveWord,.feedWord,.feedShift,.restoreWord,.dropWord}
  complete := by intro part; cases part <;> simp

private inductive ShiftRightLabel where
  | exponent | move (part : ShiftRightMove) | delimiter | inspect | scan
  | child (label : ShiftRightChild.Λ)
  deriving Fintype

private inductive ShiftRightPort where
  | live | exponent | sample | original
  deriving DecidableEq

private def shiftRightSlot : ShiftRightPort → Fin 8
  | .live => 0
  | .exponent => 5
  | .sample => 6
  | .original => 7

private abbrev ShiftRightRegister := Option ShiftRightSymbol × ShiftRightChild.σ
private abbrev ShiftRightCode := StackMachineTag.Program (Fin 8) ShiftRightSymbol ShiftRightLabel ShiftRightRegister

private def shiftRightInitial : ShiftRightRegister := (none,ShiftRightChild.initialState)
private def shiftRightNext (label : ShiftRightLabel) : ShiftRightCode := load (fun _ => shiftRightInitial) (goto fun _ => label)
private def shiftRightStop : ShiftRightCode := load (fun _ => shiftRightInitial) halt
private def shiftRightPop (port : ShiftRightPort) (rest : ShiftRightCode) : ShiftRightCode :=
  pop (shiftRightSlot port) (fun _ s => (s,ShiftRightChild.initialState)) rest
private def shiftRightKeep (ports : List ShiftRightPort) (rest : ShiftRightCode) : ShiftRightCode :=
  ports.foldr (fun port code => push (shiftRightSlot port) (fun r => r.1.getD none) code) rest

private def shiftRightChildStart : ShiftRightLabel := .child ShiftRightChild.main

private def shiftRightSource : ShiftRightMove → ShiftRightPort
  | .archiveWord => .live
  | .feedWord => .sample
  | .feedShift => .exponent
  | .restoreWord | .dropWord => .original

private def shiftRightDestination : ShiftRightMove → List ShiftRightPort
  | .archiveWord => [.sample,.original]
  | .feedWord | .feedShift => [.live]
  | .restoreWord => [.sample]
  | .dropWord => []

private def shiftRightAfter : ShiftRightMove → Option ShiftRightLabel
  | .archiveWord => some (.move .feedWord)
  | .feedWord => some .delimiter
  | .feedShift => some shiftRightChildStart
  | .restoreWord => some .scan
  | .dropWord => none

private def shiftRightChildTag :
    StackMachineTag ShiftRightSymbol ShiftRightSymbol ShiftRightChild.Λ ShiftRightLabel ShiftRightChild.σ ShiftRightRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister r := (none,r)
  readRegister := Prod.snd
  writeLabel := .child
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def shiftRightChildSlots : Fin 5 ↪ Fin 8 where
  toFun i := ⟨i.val,i.isLt.trans (by decide)⟩
  inj' := fun _ _ same => Fin.ext (congrArg (Fin.val : Fin 8 → ℕ) same)

private def shiftRightChildCode : ShiftRightLabel →
    StackMachineTag.Program (Fin 5) ShiftRightSymbol ShiftRightLabel ShiftRightRegister
  | .child label => shiftRightChildTag.returningStatement .inspect (ShiftRightChild.m label)
  | _ => halt

private def shiftRightProgram : ShiftRightLabel → ShiftRightCode
  | .exponent => shiftRightPop .live <|
      branch (fun r => decide (r.1 = some none)) (shiftRightNext (.move .archiveWord))
        (shiftRightKeep [.exponent] (shiftRightNext .exponent))
  | .move part => shiftRightPop (shiftRightSource part) <|
      branch (fun r => r.1.isSome) (shiftRightKeep (shiftRightDestination part) (shiftRightNext (.move part)))
        ((shiftRightAfter part).elim shiftRightStop shiftRightNext)
  | .delimiter => push (shiftRightSlot .live) (fun _ => none) (shiftRightNext (.move .feedShift))
  | .inspect => shiftRightPop .live <| branch (fun r => r.1.isSome)
      (shiftRightNext (.move .restoreWord)) (shiftRightNext (.move .dropWord))
  | .scan => shiftRightPop .live <| branch (fun r => decide (r.1 = some (some false)))
      (shiftRightPop .sample (shiftRightNext .scan)) shiftRightStop
  | .child label => StackIndexEmbedding.statement shiftRightChildSlots (shiftRightChildCode (.child label))

/-- Use the bounded one-hot mask to drop low bits of the preserved original word. -/
abbrev steinerBinaryShiftRightMachine : FinTM2 where
  K := Fin 8
  k₀ := 0
  k₁ := 6
  Γ _ := ShiftRightSymbol
  Λ := ShiftRightLabel
  main := .exponent
  σ := ShiftRightRegister
  initialState := shiftRightInitial
  m := shiftRightProgram

@[ext]
private structure ShiftRightWords where
  live : List ShiftRightSymbol := []
  exponent : List ShiftRightSymbol := []
  sample : List ShiftRightSymbol := []
  original : List ShiftRightSymbol := []

private def shiftRightGet (words : ShiftRightWords) : ShiftRightPort → List ShiftRightSymbol
  | .live => words.live
  | .exponent => words.exponent
  | .sample => words.sample
  | .original => words.original

private def shiftRightPut (words : ShiftRightWords) (port : ShiftRightPort) (word : List ShiftRightSymbol) : ShiftRightWords :=
  match port with
  | .live => {words with live := word}
  | .exponent => {words with exponent := word}
  | .sample => {words with sample := word}
  | .original => {words with original := word}

private def shiftRightTapes (words : ShiftRightWords) (i : Fin 8) : List ShiftRightSymbol :=
  if i = 0 then words.live else if i = 5 then words.exponent else if i = 6 then words.sample
  else if i = 7 then words.original else []

private def shiftRightCfg (label : Option ShiftRightLabel) (words : ShiftRightWords) : steinerBinaryShiftRightMachine.Cfg :=
  ⟨label,shiftRightInitial,shiftRightTapes words⟩

private abbrev ShiftRightRun (a b : steinerBinaryShiftRightMachine.Cfg) (time : ℕ) :=
  EvalsToInTime steinerBinaryShiftRightMachine.step a (some b) time

private def shiftRightOne {a b : steinerBinaryShiftRightMachine.Cfg}
    (step : steinerBinaryShiftRightMachine.step a = some b) : ShiftRightRun a b 1 :=
  ⟨⟨1,step⟩,le_rfl⟩

private def shiftRightThen {a b c : steinerBinaryShiftRightMachine.Cfg} {x y : ℕ}
    (first : ShiftRightRun a b x) (second : ShiftRightRun b c y) : ShiftRightRun a c (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ first second

private def shiftRightWithin {a b : steinerBinaryShiftRightMachine.Cfg} {x y : ℕ}
    (run : ShiftRightRun a b x) (fits : x ≤ y) : ShiftRightRun a b y := ⟨run.toEvalsTo,run.steps_le_m.trans fits⟩

private theorem shiftRightTapeRead (words : ShiftRightWords) (port : ShiftRightPort) :
    shiftRightTapes words (shiftRightSlot port) = shiftRightGet words port := by
  cases port <;> rfl

private theorem shiftRightTapeWrite (words : ShiftRightWords) (port : ShiftRightPort) (data : List ShiftRightSymbol) :
    Function.update (shiftRightTapes words) (shiftRightSlot port) data =
      shiftRightTapes (shiftRightPut words port data) := by
  cases port <;> funext i <;> fin_cases i <;> rfl

private theorem shiftRightGetPut (words : ShiftRightWords) (port read : ShiftRightPort) (data : List ShiftRightSymbol) :
    shiftRightGet (shiftRightPut words port data) read = if read = port then data else shiftRightGet words read := by
  cases port <;> cases read <;> rfl

private theorem shiftRightPutPut (words : ShiftRightWords) (port : ShiftRightPort)
    (first second : List ShiftRightSymbol) :
    shiftRightPut (shiftRightPut words port first) port second = shiftRightPut words port second := by
  cases port <;> rfl

private theorem shiftRightWordsEq {a b : ShiftRightWords} (equal : ∀ port, shiftRightGet a port = shiftRightGet b port) :
    a = b :=
  ShiftRightWords.ext
    (equal .live) (equal .exponent) (equal .sample) (equal .original)

private def shiftRightPrepend (ports : List ShiftRightPort) (data : List ShiftRightSymbol)
    (words : ShiftRightWords) : ShiftRightWords :=
  ports.foldl (fun ws port => shiftRightPut ws port (data++shiftRightGet ws port)) words

private theorem shiftRightPrependRead (ports : List ShiftRightPort) (unique : ports.Nodup)
    (data : List ShiftRightSymbol) (words : ShiftRightWords) (port : ShiftRightPort) :
    shiftRightGet (shiftRightPrepend ports data words) port =
      if port ∈ ports then data++shiftRightGet words port else shiftRightGet words port := by
  induction ports generalizing words with
  | nil => simp [shiftRightPrepend]
  | cons first rest ih =>
    let next := shiftRightPut words first (data++shiftRightGet words first)
    have separate := List.nodup_cons.mp unique
    change shiftRightGet (shiftRightPrepend rest data next) port =
      if port ∈ first::rest then data++shiftRightGet words port else shiftRightGet words port
    rw [ih separate.2,shiftRightGetPut]
    by_cases same : port = first
    · subst port; simp [separate.1]
    · simp [same,List.mem_cons]

private theorem shiftRightPrependEmpty (ports : List ShiftRightPort) (unique : ports.Nodup) (words : ShiftRightWords) :
    shiftRightPrepend ports [] words = words := by
  apply shiftRightWordsEq
  intro port
  simp only [shiftRightPrependRead ports unique,List.nil_append,ite_self]

private theorem shiftRightPrependAppend (ports : List ShiftRightPort) (unique : ports.Nodup)
    (first second : List ShiftRightSymbol) (words : ShiftRightWords) :
    shiftRightPrepend ports first (shiftRightPrepend ports second words) = shiftRightPrepend ports (first++second) words := by
  apply shiftRightWordsEq
  intro port
  by_cases present : port ∈ ports <;> simp [shiftRightPrependRead ports unique,present,List.append_assoc]

private theorem shiftRightPrependWrite (ports : List ShiftRightPort) (unique : ports.Nodup)
    (part : ShiftRightPort) (apart : part ∉ ports) (prefixWord data : List ShiftRightSymbol) (words : ShiftRightWords) :
    shiftRightPrepend ports prefixWord (shiftRightPut words part data) =
      shiftRightPut (shiftRightPrepend ports prefixWord words) part data := by
  apply shiftRightWordsEq
  intro port
  by_cases same : port = part
  · subst port
    simp [shiftRightPrependRead ports unique,shiftRightGetPut,apart]
  · simp [shiftRightPrependRead ports unique,shiftRightGetPut,same]

private theorem shiftRightKeepStepAux (ports : List ShiftRightPort) (symbol : ShiftRightSymbol)
    (rest : ShiftRightCode) (words : ShiftRightWords) :
    TM2.stepAux (shiftRightKeep ports rest)
        (some symbol,ShiftRightChild.initialState)
        (shiftRightTapes words) =
      TM2.stepAux rest
        (some symbol,ShiftRightChild.initialState)
        (shiftRightTapes (shiftRightPrepend ports [symbol] words)) := by
  induction ports generalizing words with
  | nil => rfl
  | cons port ports ih =>
    change TM2.stepAux (shiftRightKeep ports rest) _ (Function.update (shiftRightTapes words) (shiftRightSlot port)
        (symbol::shiftRightTapes words (shiftRightSlot port))) = _
    rw [shiftRightTapeRead,shiftRightTapeWrite]
    exact ih _

private theorem shiftRightMoveUnique (part : ShiftRightMove) : (shiftRightDestination part).Nodup := by
  cases part <;> decide +revert

private theorem shiftRightMoveApart (part : ShiftRightMove) : shiftRightSource part ∉ shiftRightDestination part := by
  cases part <;> decide +revert

private theorem shiftRightMoveOne (part : ShiftRightMove) (symbol : ShiftRightSymbol) (tail : List ShiftRightSymbol)
    (words : ShiftRightWords) :
    steinerBinaryShiftRightMachine.step
      (shiftRightCfg (some (.move part)) (shiftRightPut words (shiftRightSource part) (symbol::tail))) =
      some (shiftRightCfg (some (.move part))
        (shiftRightPut (shiftRightPrepend (shiftRightDestination part) [symbol] words) (shiftRightSource part) tail)) := by
  change some (TM2.stepAux (shiftRightProgram (.move part)) shiftRightInitial
    (shiftRightTapes (shiftRightPut words (shiftRightSource part) (symbol::tail)))) = _
  simp only [shiftRightProgram,shiftRightPop,TM2.stepAux,shiftRightTapeRead,shiftRightGetPut,ite_true,
    List.head?_cons,List.tail_cons,Option.isSome_some,Bool.cond_true,shiftRightTapeWrite,shiftRightPutPut]
  rw [shiftRightKeepStepAux,shiftRightPrependWrite _ (shiftRightMoveUnique part) _ (shiftRightMoveApart part)]
  rfl

private theorem shiftRightMoveLast (part : ShiftRightMove) (words : ShiftRightWords) :
    steinerBinaryShiftRightMachine.step
      (shiftRightCfg (some (.move part)) (shiftRightPut words (shiftRightSource part) [])) =
      some (shiftRightCfg (shiftRightAfter part) (shiftRightPut words (shiftRightSource part) [])) := by
  change some (TM2.stepAux (shiftRightProgram (.move part)) shiftRightInitial
    (shiftRightTapes (shiftRightPut words (shiftRightSource part) []))) = _
  simp only [shiftRightProgram,shiftRightPop,TM2.stepAux,shiftRightTapeRead,shiftRightGetPut,ite_true,
    List.head?_nil,List.tail_nil,Option.isSome_none,Bool.cond_false,shiftRightTapeWrite,shiftRightPutPut]
  cases shiftRightAfter part <;> rfl

private def shiftRightMove (part : ShiftRightMove) (word : List ShiftRightSymbol) (words : ShiftRightWords) :
    ShiftRightRun (shiftRightCfg (some (.move part)) (shiftRightPut words (shiftRightSource part) word))
      (shiftRightCfg (shiftRightAfter part) (shiftRightPut
        (shiftRightPrepend (shiftRightDestination part) word.reverse words) (shiftRightSource part) [])) (word.length+1) := by
  induction word generalizing words with
  | nil =>
    rw [List.reverse_nil,shiftRightPrependEmpty _ (shiftRightMoveUnique part)]
    exact shiftRightOne (shiftRightMoveLast part words)
  | cons symbol word ih =>
    have first := shiftRightOne (shiftRightMoveOne part symbol word words)
    have all := shiftRightThen first (ih (shiftRightPrepend (shiftRightDestination part) [symbol] words))
    rw [shiftRightPrependAppend _ (shiftRightMoveUnique part)] at all
    simpa only [List.reverse_cons,List.length_cons,Nat.add_comm] using all

private theorem shiftRightInit (word : List ShiftRightSymbol) :
    initList steinerBinaryShiftRightMachine word = shiftRightCfg (some .exponent) {live := word} := by
  apply congrArg (fun stk : Fin 8 → List ShiftRightSymbol =>
    (⟨some .exponent,shiftRightInitial,stk⟩ : steinerBinaryShiftRightMachine.Cfg))
  funext i
  simp [steinerBinaryShiftRightMachine,shiftRightTapes]

private theorem shiftRightHalt (word : List ShiftRightSymbol) :
    haltList steinerBinaryShiftRightMachine word = shiftRightCfg none {sample := word} := by
  apply congrArg (fun stk : Fin 8 → List ShiftRightSymbol =>
    (⟨none,shiftRightInitial,stk⟩ : steinerBinaryShiftRightMachine.Cfg))
  funext i
  fin_cases i <;> rfl

private theorem shiftRightDigit (bit : Bool) (tail : List ShiftRightSymbol) (words : ShiftRightWords) :
    steinerBinaryShiftRightMachine.step (shiftRightCfg (some .exponent) {words with live := some bit::tail}) =
      some (shiftRightCfg (some .exponent) {words with live := tail,exponent := some bit::words.exponent}) := by
  let updated := Function.update (shiftRightTapes {words with live := some bit::tail}) (shiftRightSlot .live) tail
  change some (⟨some .exponent,shiftRightInitial,Function.update updated (shiftRightSlot .exponent)
    (some bit::updated (shiftRightSlot .exponent))⟩ : steinerBinaryShiftRightMachine.Cfg) = _
  dsimp only [updated]
  rw [shiftRightTapeWrite,shiftRightTapeRead,shiftRightTapeWrite]
  rfl

private theorem shiftRightEndShift (tail : List ShiftRightSymbol) (words : ShiftRightWords) :
    steinerBinaryShiftRightMachine.step (shiftRightCfg (some .exponent) {words with live := none::tail}) =
      some (shiftRightCfg (some (.move .archiveWord)) {words with live := tail}) := by
  change some (⟨some (.move .archiveWord),shiftRightInitial,
    Function.update (shiftRightTapes {words with live := none::tail}) (shiftRightSlot .live) tail⟩ :
    steinerBinaryShiftRightMachine.Cfg) = _
  rw [shiftRightTapeWrite]
  rfl

private def shiftRightReadShift (shift : List Bool) (tail : List ShiftRightSymbol) (words : ShiftRightWords) :
    ShiftRightRun (shiftRightCfg (some .exponent) {words with live := shift.map some++none::tail})
      (shiftRightCfg (some (.move .archiveWord)) {words with live := tail,exponent := (shift.map some).reverse++words.exponent}) (shift.length+1) := by
  induction shift generalizing words with
  | nil => exact shiftRightOne (shiftRightEndShift tail words)
  | cons bit rest ih =>
    have first := shiftRightOne (shiftRightDigit bit (rest.map some++none::tail) words)
    have later := ih {words with exponent := some bit::words.exponent}
    have run := shiftRightThen first later
    simp only [List.map_cons,List.cons_append,List.reverse_cons,List.append_assoc,List.length_cons]
    apply shiftRightWithin run
    omega

private theorem shiftRightDelimiterStep (words : ShiftRightWords) :
    steinerBinaryShiftRightMachine.step (shiftRightCfg (some .delimiter) words) =
      some (shiftRightCfg (some (.move .feedShift)) {words with live := none::words.live}) := by
  change some (⟨some (.move .feedShift),shiftRightInitial,
    Function.update (shiftRightTapes words) (shiftRightSlot .live) (none::words.live)⟩ :
    steinerBinaryShiftRightMachine.Cfg) = _
  rw [shiftRightTapeWrite]
  rfl

private def shiftRightHeld (word : List ShiftRightSymbol) : ShiftRightWords := {original := word.reverse}

private def shiftRightPrepare (shift word : List Bool) :
    let input := encodeSteinerBinaryShiftRight shift word
    ShiftRightRun (initList steinerBinaryShiftRightMachine input)
      (shiftRightCfg (some shiftRightChildStart) {shiftRightHeld (word.map some) with live := input})
      (2*input.length+3) := by
  intro input
  let E := shift.map some
  let W := word.map some
  let held := shiftRightHeld W
  have readShift := shiftRightReadShift shift W {}
  have archive := shiftRightMove .archiveWord W {exponent := E.reverse}
  have feedWord := shiftRightMove .feedWord W.reverse {held with exponent := E.reverse}
  have mark := shiftRightOne (shiftRightDelimiterStep {held with live := W,exponent := E.reverse})
  have feedShift := shiftRightMove .feedShift E.reverse {held with live := none::W}
  simp only [shiftRightSource,shiftRightDestination,shiftRightAfter,shiftRightPut,shiftRightGet,shiftRightPrepend,
    shiftRightHeld,held,List.foldl_cons,List.foldl_nil,List.append_nil,List.length_reverse,List.reverse_reverse]
    at archive feedWord feedShift
  simp only [List.append_nil] at readShift
  rw [shiftRightInit]
  change ShiftRightRun (shiftRightCfg (some .exponent) {live := E++none::W})
    (shiftRightCfg (some shiftRightChildStart) {held with live := E++none::W}) (2*(E++none::W).length+3)
  have first := shiftRightThen (shiftRightThen readShift archive) feedWord
  apply shiftRightWithin (shiftRightThen (shiftRightThen first mark) feedShift)
  simp only [E,List.length_map,List.length_append,List.length_cons]
  omega

private noncomputable def shiftRightMounted (word : List ShiftRightSymbol) (c : ShiftRightChild.Cfg) :
    steinerBinaryShiftRightMachine.Cfg :=
  StackIndexEmbedding.configuration shiftRightChildSlots (shiftRightTapes (shiftRightHeld word))
    (shiftRightChildTag.returningConfiguration .inspect c)

private theorem shiftRightHeldBelow (word : List ShiftRightSymbol) (i : Fin 8) (below : i.val < 5) :
    shiftRightTapes (shiftRightHeld word) i = [] := by
  have apart : i ≠ 7 := by
    intro same
    subst i
    exact (by decide : ¬ (7 : Fin 8).val < 5) below
  simp [shiftRightTapes,shiftRightHeld,apart]

private theorem shiftRightBoundary (word data : List ShiftRightSymbol) (label : ShiftRightLabel) (c : ShiftRightChild.Cfg)
    (atLabel : (shiftRightChildTag.returningConfiguration .inspect c).l = some label)
    (atState : c.var = ShiftRightChild.initialState) (atTapes : ∀ i, c.stk i = if i = 0 then data else []) :
    shiftRightMounted word c = shiftRightCfg (some label) {shiftRightHeld word with live := data} := by
  let held := shiftRightHeld word
  have tapes : StackIndexEmbedding.tapesAt shiftRightChildSlots c.stk (shiftRightTapes held) =
      Function.update (shiftRightTapes held) (shiftRightSlot .live) data := by
    funext i
    have slot : shiftRightChildSlots 0 = shiftRightSlot .live := rfl
    rw [← slot]
    by_cases used : ∃ j, shiftRightChildSlots j = i
    · obtain ⟨j,rfl⟩ := used
      rw [StackIndexEmbedding.tapesAt_image,atTapes]
      by_cases same : j = 0
      · subst j; simp
      · have below : (shiftRightChildSlots j).val < 5 := j.isLt
        rw [ite_eq_right same,Function.update_of_ne (shiftRightChildSlots.injective.ne same),shiftRightHeldBelow word _ below]
    · have outside : ∀ j, shiftRightChildSlots j ≠ i := fun j equal => used ⟨j,equal⟩
      rw [StackIndexEmbedding.tapesAt_extra _ _ _ outside,Function.update_of_ne (outside 0).symm]
  change (⟨(shiftRightChildTag.returningConfiguration .inspect c).l,(none,c.var),
    StackIndexEmbedding.tapesAt shiftRightChildSlots (fun i => (c.stk i).map id) (shiftRightTapes held)⟩ :
    steinerBinaryShiftRightMachine.Cfg) = _
  simp only [List.map_id]
  rw [atLabel,atState,tapes,shiftRightTapeWrite]
  rfl

private noncomputable def shiftRightCall (word : List ShiftRightSymbol) {input output : List ShiftRightSymbol} {time : ℕ}
    (run : TM2OutputsInTime ShiftRightChild input (some output) time) :
    ShiftRightRun (shiftRightCfg (some shiftRightChildStart) {shiftRightHeld word with live := input})
      (shiftRightCfg (some .inspect) {shiftRightHeld word with live := output}) time := by
  have move {a b : ShiftRightChild.Cfg} (step : ShiftRightChild.step a = some b) :
      steinerBinaryShiftRightMachine.step (shiftRightMounted word a) = some (shiftRightMounted word b) := by
    have returned := shiftRightChildTag.step_embedded_return .inspect (host := shiftRightChildCode) (fun _ => rfl) step
    have lifted := StackIndexEmbedding.step_on shiftRightChildSlots (base := shiftRightChildCode)
      (shiftRightTapes (shiftRightHeld word)) (shiftRightChildTag.returningConfiguration .inspect a)
    rw [returned] at lifted
    rcases a with ⟨label,register,stk⟩
    cases label with
    | none => contradiction
    | some label => exact lifted
  have first := shiftRightBoundary word input shiftRightChildStart (initList ShiftRightChild input) rfl rfl (fun _ => rfl)
  have last := shiftRightBoundary word output .inspect (haltList ShiftRightChild output) rfl rfl (fun _ => rfl)
  have trace := iterate_map_some (shiftRightMounted word) move run.steps run.evals_in_steps
  rw [first,last] at trace
  exact ⟨⟨run.steps,trace⟩,run.steps_le_m⟩

private theorem shiftRightInspectAbsent (word : List ShiftRightSymbol) :
    steinerBinaryShiftRightMachine.step (shiftRightCfg (some .inspect) (shiftRightHeld word)) =
      some (shiftRightCfg (some (.move .dropWord)) (shiftRightHeld word)) := by
  change some (⟨some (.move .dropWord),shiftRightInitial,Function.update
    (shiftRightTapes (shiftRightHeld word)) (shiftRightSlot .live) []⟩ : steinerBinaryShiftRightMachine.Cfg) = _
  rw [shiftRightTapeWrite]
  rfl

private theorem shiftRightInspectPresent (word mask : List ShiftRightSymbol) :
    steinerBinaryShiftRightMachine.step (shiftRightCfg (some .inspect) {shiftRightHeld word with live := none::mask}) =
      some (shiftRightCfg (some (.move .restoreWord)) {shiftRightHeld word with live := mask}) := by
  change some (⟨some (.move .restoreWord),shiftRightInitial,Function.update
    (shiftRightTapes {shiftRightHeld word with live := none::mask}) (shiftRightSlot .live) mask⟩ :
    steinerBinaryShiftRightMachine.Cfg) = _
  rw [shiftRightTapeWrite]
  rfl

private theorem shiftRightScanLast (sample : List ShiftRightSymbol) :
    steinerBinaryShiftRightMachine.step (shiftRightCfg (some .scan) {live := [some true],sample := sample}) =
      some (haltList steinerBinaryShiftRightMachine sample) := by
  rw [shiftRightHalt]
  change some (⟨none,shiftRightInitial,Function.update
    (shiftRightTapes {live := [some true],sample := sample}) (shiftRightSlot .live) []⟩ :
    steinerBinaryShiftRightMachine.Cfg) = _
  rw [shiftRightTapeWrite]
  rfl

private theorem shiftRightScanOne (mask sample : List ShiftRightSymbol) :
    steinerBinaryShiftRightMachine.step (shiftRightCfg (some .scan) {live := some false::mask,sample := sample}) =
      some (shiftRightCfg (some .scan) {live := mask,sample := sample.tail}) := by
  let changed := Function.update (shiftRightTapes {live := some false::mask,sample := sample}) (shiftRightSlot .live) mask
  change some (⟨some .scan,shiftRightInitial,Function.update
    changed (shiftRightSlot .sample) (changed (shiftRightSlot .sample)).tail⟩ :
    steinerBinaryShiftRightMachine.Cfg) = _
  dsimp only [changed]
  rw [shiftRightTapeWrite,shiftRightTapeRead,shiftRightTapeWrite]
  rfl

private def shiftRightScanMask (count : ℕ) (word : List Bool) :
    ShiftRightRun (shiftRightCfg (some .scan) {live := List.replicate count (some false)++[some true],sample := word.map some})
      (haltList steinerBinaryShiftRightMachine ((word.drop count).map some)) (count+1) := by
  induction count generalizing word with
  | zero => exact shiftRightOne (shiftRightScanLast (word.map some))
  | succ count ih =>
    let mask := List.replicate count (some false)++[some true]
    have first := shiftRightOne (shiftRightScanOne mask (word.map some))
    have rest := ih word.tail
    have tailShape : (word.map some).tail = word.tail.map some := by cases word <;> rfl
    have dropShape : word.tail.drop count = word.drop (count+1) := by
      cases word <;> simp only [List.tail_nil,List.tail_cons,List.drop_nil,List.drop_succ_cons]
    rw [tailShape] at first
    rw [dropShape] at rest
    simp only [List.replicate_succ,List.cons_append]
    apply shiftRightWithin (shiftRightThen first rest)
    omega

private def shiftRightReject (word : List ShiftRightSymbol) :
    ShiftRightRun (shiftRightCfg (some .inspect) (shiftRightHeld word))
      (haltList steinerBinaryShiftRightMachine []) (word.length+2) := by
  have inspect := shiftRightOne (shiftRightInspectAbsent word)
  have drop := shiftRightMove .dropWord word.reverse {}
  simp only [shiftRightSource,shiftRightDestination,shiftRightAfter,shiftRightPut,shiftRightPrepend,List.foldl_nil,
    List.length_reverse] at drop
  rw [shiftRightHalt]
  apply shiftRightWithin (shiftRightThen inspect drop)
  omega

private def shiftRightAccept (count : ℕ) (word : List Bool) :
    let mask := List.replicate count (some false)++[some true]
    ShiftRightRun (shiftRightCfg (some .inspect) {shiftRightHeld (word.map some) with live := none::mask})
      (haltList steinerBinaryShiftRightMachine ((word.drop count).map some)) (word.length+count+3) := by
  intro mask
  let W := word.map some
  have inspect := shiftRightOne (shiftRightInspectPresent W mask)
  have restore := shiftRightMove .restoreWord W.reverse {live := mask}
  simp only [shiftRightSource,shiftRightDestination,shiftRightAfter,shiftRightPut,shiftRightGet,shiftRightPrepend,
    List.foldl_cons,List.foldl_nil,List.append_nil,List.reverse_reverse,List.length_reverse,W,List.length_map] at restore
  have scan := shiftRightScanMask count word
  apply shiftRightWithin (shiftRightThen (shiftRightThen inspect restore) scan)
  omega

/-- The raw input is sufficient for the candidate and all additional scans. -/
def steinerBinaryShiftRightTime (size : ℕ) : ℕ := steinerBinaryPowerCandidateTime size+4*size+6

/-- For any binary exponent the machine returns the original high-bit suffix. -/
noncomputable def steinerBinaryShiftRightMachine_run (shift word : List Bool) :
    let input := encodeSteinerBinaryShiftRight shift word
    TM2OutputsInTime steinerBinaryShiftRightMachine input (some (steinerBinaryShiftRightAnswer shift word))
      (steinerBinaryShiftRightTime input.length) := by
  let I := encodeSteinerBinaryShiftRight shift word
  let X := I.length
  let W := word.map some
  let k := binaryWordValue shift
  have size : X = shift.length+word.length+1 := by
    change ((shift.map some)++none::W).length = _
    simp only [List.length_append,List.length_cons,List.length_map,W]
    omega
  have prepare := shiftRightPrepare shift word
  have native := steinerBinaryPowerCandidateMachine_run shift word
  change TM2OutputsInTime ShiftRightChild I (some (steinerBinaryPowerCandidateAnswer shift word))
    (steinerBinaryPowerCandidateTime X) at native
  have scan := shiftRightCall W native
  change TM2OutputsInTime steinerBinaryShiftRightMachine I (some ((word.drop k).map some)) (steinerBinaryShiftRightTime X)
  by_cases fits : k < word.length
  · rw [shiftRightMaskPresent shift word fits] at scan
    have answer := shiftRightAccept k word
    apply shiftRightWithin (shiftRightThen (shiftRightThen prepare scan) answer)
    change 2*X+3+steinerBinaryPowerCandidateTime X+(word.length+k+3) ≤ steinerBinaryPowerCandidateTime X+4*X+6
    omega
  · have beyond : word.length ≤ k := Nat.le_of_not_gt fits
    rw [shiftRightMaskAbsent shift word beyond] at scan
    have answer := shiftRightReject W
    rw [List.drop_eq_nil_of_le beyond,List.map_nil]
    apply shiftRightWithin (shiftRightThen (shiftRightThen prepare scan) answer)
    change 2*X+3+steinerBinaryPowerCandidateTime X+(W.length+2) ≤ steinerBinaryPowerCandidateTime X+4*X+6
    simp only [W,List.length_map]
    omega

/-- The binary shift has a uniform polynomial in the supplied frame length. -/
noncomputable def steinerBinaryShiftRightMachine_polytime :
    TM2ComputableInPolyTime
      (fun input : List Bool × List Bool => encodeSteinerBinaryShiftRight input.1 input.2)
      id (fun input => steinerBinaryShiftRightAnswer input.1 input.2) where
  tm := steinerBinaryShiftRightMachine
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time := steinerBinaryPowerCandidateMachine_polytime.time+Polynomial.C 4*Polynomial.X+Polynomial.C 6
  outputsFun input := by
    simpa only [Equiv.refl,List.map_id_fun,id_eq,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X,
      steinerBinaryPowerCandidateMachine_polytime,steinerBinaryPowerCandidateTime,steinerBinaryShiftRightTime]
      using steinerBinaryShiftRightMachine_run input.1 input.2

end OnlineReachabilityPreservers
