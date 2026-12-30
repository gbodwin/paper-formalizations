import OnlineReachabilityPreservers.SteinerBinaryIndexedWork
import OnlineReachabilityPreservers.SteinerStackReturn

/-! Read one exact binary word in a dense ordered table at a supplied unary address. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

/-- Each word carries a delimiter after its digits, including an empty word. -/
def encodeSteinerUnaryBitCells (cells : List (List Bool)) : List (Option Bool) :=
  cells.flatMap fun word => word.map some++[none]

/-- The supplied address is unary and the table entries keep their binary digits. -/
def encodeSteinerUnaryBitWordLookup (cells : List (List Bool)) (address : ℕ) : List (Option Bool) :=
  List.replicate address (some true)++none::encodeSteinerUnaryBitCells cells

/-- The optional word distinguishes an empty selected cell from a missing address. -/
def encodeSteinerUnaryBitWordLookupOutput : Option (List Bool) → List (Option Bool)
  | none => []
  | some word => none::word.map some

def steinerUnaryBitWordLookupAnswer (cells : List (List Bool)) (address : ℕ) : List (Option Bool) :=
  encodeSteinerUnaryBitWordLookupOutput cells[address]?

/-- The read at the natural row-major address is exactly the metered binary address read. -/
theorem steinerUnaryBitWordLookupAnswer_binaryAddress (cells : List (List Bool)) (base row column : List Bool) :
    steinerUnaryBitWordLookupAnswer cells (binaryWordValue column+binaryWordValue base*binaryWordValue row) =
      encodeSteinerUnaryBitWordLookupOutput (thinLoadAccessWithBinaryWork cells base row column none).1.1 := by
  let address := binaryPairAddressWithWork base row column
  let accessed := accessBinaryIndexedListWithWork (none : Option (List Bool)) address.1 cells
  have value := (binaryPairAddressWithWork_spec base row column).1
  have read := (accessBinaryIndexedListWithWork_spec (none : Option (List Bool)) address.1 cells).1
  change binaryWordValue address.1 = binaryWordValue column+binaryWordValue base*binaryWordValue row at value
  change accessed.1.1 = cells[binaryWordValue address.1]? at read
  change steinerUnaryBitWordLookupAnswer cells _ = encodeSteinerUnaryBitWordLookupOutput accessed.1.1
  rw [read,value]
  rfl

private abbrev BitWordLookupSymbol := Option Bool

private inductive BitWordLookupMove where
  | clearInput (found : Bool) | clearCount (found : Bool) | emit (found : Bool)
  deriving DecidableEq, Fintype

private inductive BitWordLookupLabel where
  | address | select | skip | read | move (part : BitWordLookupMove)
  deriving Fintype

private inductive BitWordLookupPort where
  | live | count | result
  deriving DecidableEq

private def bitWordLookupSlot : BitWordLookupPort → Fin 3
  | .live => 0
  | .count => 1
  | .result => 2

private abbrev BitWordLookupRegister := Option BitWordLookupSymbol
private abbrev BitWordLookupCode := StackMachineTag.Program (Fin 3) BitWordLookupSymbol BitWordLookupLabel BitWordLookupRegister

private def bitWordLookupNext (label : BitWordLookupLabel) : BitWordLookupCode := load (fun _ => none) (goto fun _ => label)
private def bitWordLookupStop : BitWordLookupCode := load (fun _ => none) halt
private def bitWordLookupPop (port : BitWordLookupPort) (rest : BitWordLookupCode) : BitWordLookupCode :=
  pop (bitWordLookupSlot port) (fun _ word => word) rest

private def bitWordLookupKeep (ports : List BitWordLookupPort) (rest : BitWordLookupCode) : BitWordLookupCode :=
  ports.foldr (fun port code => push (bitWordLookupSlot port) (fun r => r.getD none) code) rest

private def bitWordLookupMoveFrom : BitWordLookupMove → BitWordLookupPort
  | .clearInput _ => .live
  | .clearCount _ => .count
  | .emit _ => .result

private def bitWordLookupMoveTo : BitWordLookupMove → List BitWordLookupPort
  | .emit true => [.live]
  | _ => []

private def bitWordLookupMoveNext : BitWordLookupMove → Option BitWordLookupLabel
  | .clearInput found => some (.move (.clearCount found))
  | .clearCount found => some (.move (.emit found))
  | .emit _ => none

private def bitWordLookupMovePrefix : BitWordLookupMove → Option (BitWordLookupPort × BitWordLookupSymbol)
  | .emit true => some (.live,none)
  | _ => none

private def bitWordLookupMoveEnd (part : BitWordLookupMove) : BitWordLookupCode :=
  let next := (bitWordLookupMoveNext part).elim bitWordLookupStop bitWordLookupNext
  (bitWordLookupMovePrefix part).elim next (fun (port,symbol) => push (bitWordLookupSlot port) (fun _ => symbol) next)

private def bitWordLookupMissing : BitWordLookupCode := bitWordLookupNext (.move (.clearInput false))

private def bitWordLookupProgram : BitWordLookupLabel → BitWordLookupCode
  | .address => bitWordLookupPop .live <|
      branch (fun r => decide (r = some none)) (bitWordLookupNext .select) (bitWordLookupKeep [.count] (bitWordLookupNext .address))
  | .select => bitWordLookupPop .count <|
      branch Option.isSome (bitWordLookupNext .skip) (bitWordLookupNext .read)
  | .skip => bitWordLookupPop .live <| branch Option.isSome
      (branch (fun r => decide (r = some none)) (bitWordLookupNext .select) (bitWordLookupNext .skip)) bitWordLookupMissing
  | .read => bitWordLookupPop .live <| branch Option.isSome
      (branch (fun r => decide (r = some none)) (bitWordLookupNext (.move (.clearInput true)))
        (bitWordLookupKeep [.result] (bitWordLookupNext .read))) bitWordLookupMissing
  | .move part => bitWordLookupPop (bitWordLookupMoveFrom part) <|
      branch Option.isSome (bitWordLookupKeep (bitWordLookupMoveTo part) (bitWordLookupNext (.move part)))
        (bitWordLookupMoveEnd part)

/-- Read or skip whole delimited binary cells until the unary address is reached. -/
abbrev steinerUnaryBitWordLookupMachine : FinTM2 where
  K := Fin 3
  k₀ := 0
  k₁ := 0
  Γ _ := BitWordLookupSymbol
  Λ := BitWordLookupLabel
  main := .address
  σ := BitWordLookupRegister
  initialState := none
  m := bitWordLookupProgram

private def bitWordLookupInitial : BitWordLookupRegister := none

@[ext]
private structure BitWordLookupWords where
  live : List BitWordLookupSymbol := []
  count : List BitWordLookupSymbol := []
  result : List BitWordLookupSymbol := []

private def bitWordLookupGet (words : BitWordLookupWords) : BitWordLookupPort → List BitWordLookupSymbol
  | .live => words.live
  | .count => words.count
  | .result => words.result

private def bitWordLookupPut (words : BitWordLookupWords) (port : BitWordLookupPort) (word : List BitWordLookupSymbol) : BitWordLookupWords :=
  match port with
  | .live => {words with live := word}
  | .count => {words with count := word}
  | .result => {words with result := word}

private def bitWordLookupTapes (words : BitWordLookupWords) (i : Fin 3) : List BitWordLookupSymbol :=
  if i = 0 then words.live else if i = 1 then words.count else words.result

private def bitWordLookupCfg (label : Option BitWordLookupLabel) (words : BitWordLookupWords) : steinerUnaryBitWordLookupMachine.Cfg :=
  ⟨label,bitWordLookupInitial,bitWordLookupTapes words⟩

private abbrev BitWordLookupRun (a b : steinerUnaryBitWordLookupMachine.Cfg) (time : ℕ) :=
  EvalsToInTime steinerUnaryBitWordLookupMachine.step a (some b) time

private def bitWordLookupOne {a b : steinerUnaryBitWordLookupMachine.Cfg}
    (step : steinerUnaryBitWordLookupMachine.step a = some b) : BitWordLookupRun a b 1 :=
  ⟨⟨1,step⟩,le_rfl⟩

private def bitWordLookupThen {a b c : steinerUnaryBitWordLookupMachine.Cfg} {x y : ℕ}
    (first : BitWordLookupRun a b x) (second : BitWordLookupRun b c y) : BitWordLookupRun a c (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ first second

private def bitWordLookupWithin {a b : steinerUnaryBitWordLookupMachine.Cfg} {x y : ℕ}
    (run : BitWordLookupRun a b x) (fits : x ≤ y) : BitWordLookupRun a b y := ⟨run.toEvalsTo,run.steps_le_m.trans fits⟩

private theorem bitWordLookupRead (words : BitWordLookupWords) (port : BitWordLookupPort) :
    bitWordLookupTapes words (bitWordLookupSlot port) = bitWordLookupGet words port := by
  cases port <;> rfl

private theorem bitWordLookupWrite (words : BitWordLookupWords) (port : BitWordLookupPort) (data : List BitWordLookupSymbol) :
    Function.update (bitWordLookupTapes words) (bitWordLookupSlot port) data =
      bitWordLookupTapes (bitWordLookupPut words port data) := by
  cases port <;> funext i <;> fin_cases i <;> rfl

private theorem bitWordLookupGetPut (words : BitWordLookupWords) (port read : BitWordLookupPort) (data : List BitWordLookupSymbol) :
    bitWordLookupGet (bitWordLookupPut words port data) read = if read = port then data else bitWordLookupGet words read := by
  cases port <;> cases read <;> rfl

private theorem bitWordLookupPutPut (words : BitWordLookupWords) (port : BitWordLookupPort)
    (first second : List BitWordLookupSymbol) :
    bitWordLookupPut (bitWordLookupPut words port first) port second = bitWordLookupPut words port second := by
  cases port <;> rfl

private theorem bitWordLookupWordsEq {a b : BitWordLookupWords} (equal : ∀ port, bitWordLookupGet a port = bitWordLookupGet b port) :
    a = b :=
  BitWordLookupWords.ext (equal .live) (equal .count) (equal .result)

private def bitWordLookupPrepend (ports : List BitWordLookupPort) (data : List BitWordLookupSymbol)
    (words : BitWordLookupWords) : BitWordLookupWords :=
  ports.foldl (fun ws port => bitWordLookupPut ws port (data++bitWordLookupGet ws port)) words

private theorem bitWordLookupPrependRead (ports : List BitWordLookupPort) (unique : ports.Nodup)
    (data : List BitWordLookupSymbol) (words : BitWordLookupWords) (port : BitWordLookupPort) :
    bitWordLookupGet (bitWordLookupPrepend ports data words) port =
      if port ∈ ports then data++bitWordLookupGet words port else bitWordLookupGet words port := by
  induction ports generalizing words with
  | nil => simp [bitWordLookupPrepend]
  | cons headPort rest ih =>
    let next := bitWordLookupPut words headPort (data++bitWordLookupGet words headPort)
    have separate := List.nodup_cons.mp unique
    change bitWordLookupGet (bitWordLookupPrepend rest data next) port =
      if port ∈ headPort::rest then data++bitWordLookupGet words port else bitWordLookupGet words port
    rw [ih separate.2,bitWordLookupGetPut]
    by_cases same : port = headPort
    · subst port; simp [separate.1]
    · simp [same,List.mem_cons]

private theorem bitWordLookupPrependEmpty (ports : List BitWordLookupPort) (unique : ports.Nodup) (words : BitWordLookupWords) :
    bitWordLookupPrepend ports [] words = words := by
  apply bitWordLookupWordsEq
  intro port
  simp only [bitWordLookupPrependRead ports unique,List.nil_append,ite_self]

private theorem bitWordLookupPrependAppend (ports : List BitWordLookupPort) (unique : ports.Nodup)
    (first second : List BitWordLookupSymbol) (words : BitWordLookupWords) :
    bitWordLookupPrepend ports first (bitWordLookupPrepend ports second words) = bitWordLookupPrepend ports (first++second) words := by
  apply bitWordLookupWordsEq
  intro port
  by_cases present : port ∈ ports <;> simp [bitWordLookupPrependRead ports unique,present,List.append_assoc]

private theorem bitWordLookupPrependWrite (ports : List BitWordLookupPort) (unique : ports.Nodup)
    (part : BitWordLookupPort) (apart : part ∉ ports) (prefixWord data : List BitWordLookupSymbol) (words : BitWordLookupWords) :
    bitWordLookupPrepend ports prefixWord (bitWordLookupPut words part data) =
      bitWordLookupPut (bitWordLookupPrepend ports prefixWord words) part data := by
  apply bitWordLookupWordsEq
  intro port
  by_cases same : port = part
  · subst port
    simp [bitWordLookupPrependRead ports unique,bitWordLookupGetPut,apart]
  · simp [bitWordLookupPrependRead ports unique,bitWordLookupGetPut,same]

private theorem bitWordLookupKeepStepAux (ports : List BitWordLookupPort) (symbol : BitWordLookupSymbol)
    (rest : BitWordLookupCode) (words : BitWordLookupWords) :
    TM2.stepAux (bitWordLookupKeep ports rest)
        (some symbol)
        (bitWordLookupTapes words) =
      TM2.stepAux rest
        (some symbol)
        (bitWordLookupTapes (bitWordLookupPrepend ports [symbol] words)) := by
  induction ports generalizing words with
  | nil => rfl
  | cons port ports ih =>
    change TM2.stepAux (bitWordLookupKeep ports rest) _ (Function.update (bitWordLookupTapes words) (bitWordLookupSlot port)
        (symbol::bitWordLookupTapes words (bitWordLookupSlot port))) = _
    rw [bitWordLookupRead,bitWordLookupWrite]
    exact ih _

private theorem bitWordLookupMoveUnique (part : BitWordLookupMove) : (bitWordLookupMoveTo part).Nodup := by
  cases part <;> decide +revert

private theorem bitWordLookupMoveApart (part : BitWordLookupMove) : bitWordLookupMoveFrom part ∉ bitWordLookupMoveTo part := by
  cases part <;> decide +revert

private def bitWordLookupFinalWords (part : BitWordLookupMove) (words : BitWordLookupWords) : BitWordLookupWords :=
  (bitWordLookupMovePrefix part).elim words fun (port,symbol) => bitWordLookupPut words port (symbol::bitWordLookupGet words port)

private theorem bitWordLookupMoveOne (part : BitWordLookupMove) (symbol : BitWordLookupSymbol) (tail : List BitWordLookupSymbol)
    (words : BitWordLookupWords) :
    steinerUnaryBitWordLookupMachine.step
      (bitWordLookupCfg (some (.move part)) (bitWordLookupPut words (bitWordLookupMoveFrom part) (symbol::tail))) =
      some (bitWordLookupCfg (some (.move part))
        (bitWordLookupPut (bitWordLookupPrepend (bitWordLookupMoveTo part) [symbol] words) (bitWordLookupMoveFrom part) tail)) := by
  change some (TM2.stepAux (bitWordLookupProgram (.move part)) bitWordLookupInitial
    (bitWordLookupTapes (bitWordLookupPut words (bitWordLookupMoveFrom part) (symbol::tail)))) = _
  simp only [bitWordLookupProgram,bitWordLookupPop,TM2.stepAux,bitWordLookupRead,bitWordLookupGetPut,ite_true,
    List.head?_cons,List.tail_cons,Option.isSome_some,Bool.cond_true,bitWordLookupWrite,bitWordLookupPutPut]
  rw [bitWordLookupKeepStepAux,bitWordLookupPrependWrite _ (bitWordLookupMoveUnique part) _ (bitWordLookupMoveApart part)]
  rfl

private theorem bitWordLookupMoveLast (part : BitWordLookupMove) (words : BitWordLookupWords) :
    steinerUnaryBitWordLookupMachine.step
      (bitWordLookupCfg (some (.move part)) (bitWordLookupPut words (bitWordLookupMoveFrom part) [])) =
      some (bitWordLookupCfg (bitWordLookupMoveNext part) (bitWordLookupFinalWords part (bitWordLookupPut words (bitWordLookupMoveFrom part) []))) := by
  change some (TM2.stepAux (bitWordLookupProgram (.move part)) bitWordLookupInitial
    (bitWordLookupTapes (bitWordLookupPut words (bitWordLookupMoveFrom part) []))) = _
  simp only [bitWordLookupProgram,bitWordLookupPop,TM2.stepAux,bitWordLookupRead,bitWordLookupGetPut,ite_true,
    List.head?_nil,List.tail_nil,Option.isSome_none,Bool.cond_false,bitWordLookupWrite,bitWordLookupPutPut]
  unfold bitWordLookupMoveEnd bitWordLookupFinalWords
  cases chosen : bitWordLookupMovePrefix part with
  | none => cases bitWordLookupMoveNext part <;> rfl
  | some pair =>
    obtain ⟨port,symbol⟩ := pair
    change some (TM2.stepAux ((bitWordLookupMoveNext part).elim bitWordLookupStop bitWordLookupNext) bitWordLookupInitial
      (Function.update _ _ _)) = _
    rw [bitWordLookupWrite]
    simp only [bitWordLookupRead]
    cases bitWordLookupMoveNext part <;> rfl

private def bitWordLookupMove (part : BitWordLookupMove) (word : List BitWordLookupSymbol) (words : BitWordLookupWords) :
    BitWordLookupRun (bitWordLookupCfg (some (.move part)) (bitWordLookupPut words (bitWordLookupMoveFrom part) word))
      (bitWordLookupCfg (bitWordLookupMoveNext part) (bitWordLookupFinalWords part (bitWordLookupPut
        (bitWordLookupPrepend (bitWordLookupMoveTo part) word.reverse words) (bitWordLookupMoveFrom part) []))) (word.length+1) := by
  induction word generalizing words with
  | nil =>
    rw [List.reverse_nil,bitWordLookupPrependEmpty _ (bitWordLookupMoveUnique part)]
    exact bitWordLookupOne (bitWordLookupMoveLast part words)
  | cons symbol word ih =>
    have first := bitWordLookupOne (bitWordLookupMoveOne part symbol word words)
    have all := bitWordLookupThen first (ih (bitWordLookupPrepend (bitWordLookupMoveTo part) [symbol] words))
    rw [bitWordLookupPrependAppend _ (bitWordLookupMoveUnique part)] at all
    simpa only [List.reverse_cons,List.length_cons,Nat.add_comm] using all

private theorem bitWordLookupInit (word : List BitWordLookupSymbol) :
    initList steinerUnaryBitWordLookupMachine word = bitWordLookupCfg (some .address) {live := word} := by
  apply congrArg (fun stk : Fin 3 → List BitWordLookupSymbol =>
    (⟨some .address,bitWordLookupInitial,stk⟩ : steinerUnaryBitWordLookupMachine.Cfg))
  funext i
  simp [steinerUnaryBitWordLookupMachine,bitWordLookupTapes]

private theorem bitWordLookupHalt (word : List BitWordLookupSymbol) :
    haltList steinerUnaryBitWordLookupMachine word = bitWordLookupCfg none {live := word} := by
  apply congrArg (fun stk : Fin 3 → List BitWordLookupSymbol =>
    (⟨none,bitWordLookupInitial,stk⟩ : steinerUnaryBitWordLookupMachine.Cfg))
  funext i
  by_cases out : i = 0
  · subst i; rfl
  · fin_cases i <;> first | contradiction | rfl

private abbrev bitWordLookupTallies (address : ℕ) : List BitWordLookupSymbol := List.replicate address (some true)

private theorem bitWordLookupAddressStep (last : Bool) (rest : List BitWordLookupSymbol) (words : BitWordLookupWords) :
    let symbol : BitWordLookupSymbol := if last then none else some true
    steinerUnaryBitWordLookupMachine.step (bitWordLookupCfg (some .address) {words with live := symbol::rest}) =
      some (bitWordLookupCfg (some (if last then .select else .address))
        {words with live := rest,count := if last then words.count else symbol::words.count}) := by
  cases last with
  | false =>
    change some (⟨some .address,bitWordLookupInitial,Function.update (Function.update
      (bitWordLookupTapes {words with live := some true::rest}) (bitWordLookupSlot .live) rest)
      (bitWordLookupSlot .count) (some true::words.count)⟩ : steinerUnaryBitWordLookupMachine.Cfg) = _
    rw [bitWordLookupWrite,bitWordLookupWrite]
    rfl
  | true =>
    change some (⟨some .select,bitWordLookupInitial,Function.update
      (bitWordLookupTapes {words with live := none::rest}) (bitWordLookupSlot .live) rest⟩ : steinerUnaryBitWordLookupMachine.Cfg) = _
    rw [bitWordLookupWrite]
    rfl

private def bitWordLookupAddress (address : ℕ) (rest : List BitWordLookupSymbol) (words : BitWordLookupWords) :
    BitWordLookupRun (bitWordLookupCfg (some .address) {words with live := bitWordLookupTallies address++none::rest})
      (bitWordLookupCfg (some .select) {words with live := rest,count := (bitWordLookupTallies address).reverse++words.count})
      (address+1) := by
  induction address generalizing words with
  | zero => exact bitWordLookupOne (bitWordLookupAddressStep true rest words)
  | succ address ih =>
    have first := bitWordLookupOne (bitWordLookupAddressStep false (bitWordLookupTallies address++none::rest) words)
    have tail := ih {words with count := some true::words.count}
    simpa only [List.replicate_succ,Bool.false_eq_true,ite_false,List.cons_append,List.reverse_cons,List.append_assoc,
      List.singleton_append,List.nil_append,Nat.add_comm] using bitWordLookupThen first tail

private theorem bitWordLookupSelect (count : List BitWordLookupSymbol) (words : BitWordLookupWords) :
    steinerUnaryBitWordLookupMachine.step (bitWordLookupCfg (some .select) {words with count := count}) =
      some (bitWordLookupCfg (some (if count.isEmpty then .read else .skip)) {words with count := count.tail}) := by
  cases count <;>
    change some (⟨some _,bitWordLookupInitial,Function.update (bitWordLookupTapes {words with count := _})
      (bitWordLookupSlot .count) _⟩ : steinerUnaryBitWordLookupMachine.Cfg) = _ <;>
    rw [bitWordLookupWrite] <;> rfl

private def bitWordLookupScanLabel (keep : Bool) : BitWordLookupLabel := if keep then .read else .skip
private def bitWordLookupEndLabel (keep : Bool) : BitWordLookupLabel := if keep then .move (.clearInput true) else .select

private theorem bitWordLookupCellBit (keep bit : Bool) (rest : List BitWordLookupSymbol) (words : BitWordLookupWords) :
    steinerUnaryBitWordLookupMachine.step (bitWordLookupCfg (some (bitWordLookupScanLabel keep)) {words with live := some bit::rest}) =
      some (bitWordLookupCfg (some (bitWordLookupScanLabel keep))
        {words with live := rest,result := if keep then some bit::words.result else words.result}) := by
  cases keep with
  | false =>
    change some (⟨some .skip,bitWordLookupInitial,Function.update
      (bitWordLookupTapes {words with live := some bit::rest}) (bitWordLookupSlot .live) rest⟩ : steinerUnaryBitWordLookupMachine.Cfg) = _
    rw [bitWordLookupWrite]
    rfl
  | true =>
    change some (⟨some .read,bitWordLookupInitial,Function.update (Function.update
      (bitWordLookupTapes {words with live := some bit::rest}) (bitWordLookupSlot .live) rest)
      (bitWordLookupSlot .result) (some bit::words.result)⟩ : steinerUnaryBitWordLookupMachine.Cfg) = _
    rw [bitWordLookupWrite,bitWordLookupWrite]
    rfl

private theorem bitWordLookupCellEnd (keep : Bool) (rest : List BitWordLookupSymbol) (words : BitWordLookupWords) :
    steinerUnaryBitWordLookupMachine.step (bitWordLookupCfg (some (bitWordLookupScanLabel keep)) {words with live := none::rest}) =
      some (bitWordLookupCfg (some (bitWordLookupEndLabel keep)) {words with live := rest}) := by
  cases keep <;>
    change some (⟨some _,bitWordLookupInitial,Function.update (bitWordLookupTapes {words with live := none::rest})
      (bitWordLookupSlot .live) rest⟩ : steinerUnaryBitWordLookupMachine.Cfg) = _ <;>
    rw [bitWordLookupWrite] <;> rfl

private theorem bitWordLookupNoCell (keep : Bool) (words : BitWordLookupWords) :
    steinerUnaryBitWordLookupMachine.step (bitWordLookupCfg (some (bitWordLookupScanLabel keep)) {words with live := []}) =
      some (bitWordLookupCfg (some (.move (.clearInput false))) {words with live := []}) := by
  cases keep <;>
    change some (⟨some (.move (.clearInput false)),bitWordLookupInitial,Function.update (bitWordLookupTapes {words with live := []})
      (bitWordLookupSlot .live) []⟩ : steinerUnaryBitWordLookupMachine.Cfg) = _ <;>
    rw [bitWordLookupWrite] <;> rfl

private def bitWordLookupScan (keep : Bool) (word : List Bool) (rest : List BitWordLookupSymbol) (words : BitWordLookupWords) :
    BitWordLookupRun (bitWordLookupCfg (some (bitWordLookupScanLabel keep)) {words with live := word.map some++none::rest})
      (bitWordLookupCfg (some (bitWordLookupEndLabel keep))
        {words with live := rest,result := if keep then (word.map some).reverse++words.result else words.result}) (word.length+1) := by
  induction word generalizing words with
  | nil => cases keep <;> exact bitWordLookupOne (bitWordLookupCellEnd _ rest words)
  | cons bit word ih =>
    have first := bitWordLookupOne (bitWordLookupCellBit keep bit (word.map some++none::rest) words)
    have tail := ih {words with result := if keep then some bit::words.result else words.result}
    cases keep <;> simpa only [Bool.false_eq_true,ite_false,ite_true,List.map_cons,List.cons_append,List.reverse_cons,
      List.append_assoc,List.singleton_append,List.nil_append,List.length_cons,Nat.add_comm] using bitWordLookupThen first tail

private def bitWordLookupFinish (found : Bool) (live count result : List BitWordLookupSymbol) :
    BitWordLookupRun (bitWordLookupCfg (some (.move (.clearInput found))) {live := live,count := count,result := result})
      (haltList steinerUnaryBitWordLookupMachine (if found then none::result.reverse else [])) (live.length+count.length+result.length+3) := by
  have clear := bitWordLookupMove (.clearInput found) live {count := count,result := result}
  have meter := bitWordLookupMove (.clearCount found) count {result := result}
  have write := bitWordLookupMove (.emit found) result {}
  rw [bitWordLookupHalt]
  cases found <;>
    simp only [bitWordLookupMoveFrom,bitWordLookupMoveTo,bitWordLookupMoveNext,bitWordLookupMovePrefix,bitWordLookupFinalWords,
      Option.elim_none,Option.elim_some,bitWordLookupPut,bitWordLookupGet,bitWordLookupPrepend,
      List.foldl_cons,List.foldl_nil,List.append_nil,Bool.false_eq_true,ite_false,ite_true] at clear meter write ⊢ <;>
    apply bitWordLookupWithin (bitWordLookupThen (bitWordLookupThen clear meter) write) <;> omega

theorem encodeSteinerUnaryBitCells_cons (word : List Bool) (cells : List (List Bool)) :
    encodeSteinerUnaryBitCells (word::cells) = word.map some++none::encodeSteinerUnaryBitCells cells := by
  simp only [encodeSteinerUnaryBitCells,List.flatMap_cons,List.append_assoc,List.singleton_append]

private def bitWordLookupSeek (cells : List (List Bool)) (address : ℕ) :
    BitWordLookupRun (bitWordLookupCfg (some .select) {live := encodeSteinerUnaryBitCells cells,count := bitWordLookupTallies address})
      (haltList steinerUnaryBitWordLookupMachine (steinerUnaryBitWordLookupAnswer cells address))
      (2*(encodeSteinerUnaryBitCells cells).length+2*address+6) := by
  induction address generalizing cells with
  | zero =>
    cases cells with
    | nil =>
      have seek := bitWordLookupOne (bitWordLookupSelect [] {})
      have missing := bitWordLookupOne (bitWordLookupNoCell true {})
      have finish := bitWordLookupFinish false [] [] []
      exact bitWordLookupWithin (bitWordLookupThen (bitWordLookupThen seek missing) finish) (by decide)
    | cons cell cells =>
      let R := encodeSteinerUnaryBitCells cells
      let W := cell.map some
      have seek := bitWordLookupOne (bitWordLookupSelect [] {live := W++none::R})
      have read := bitWordLookupScan true cell R {}
      have finish := bitWordLookupFinish true R [] W.reverse
      simp only [ite_true,List.append_nil] at read
      simp only [ite_true,List.reverse_reverse,List.length_reverse] at finish
      have all := bitWordLookupThen (bitWordLookupThen seek read) finish
      rw [encodeSteinerUnaryBitCells_cons,steinerUnaryBitWordLookupAnswer,List.getElem?_cons_zero]
      apply bitWordLookupWithin all
      change 1+(cell.length+1)+(R.length+0+W.length+3) ≤ 2*(W++none::R).length+2*0+6
      simp only [W,List.length_map,List.length_append,List.length_cons]
      omega
  | succ address ih =>
    let meter := bitWordLookupTallies address
    cases cells with
    | nil =>
      have seek := bitWordLookupOne (bitWordLookupSelect (some true::meter) {})
      have missing := bitWordLookupOne (bitWordLookupNoCell false {count := meter})
      have finish := bitWordLookupFinish false [] meter []
      have all := bitWordLookupThen (bitWordLookupThen seek missing) finish
      have exposed : bitWordLookupTallies (address+1) = some true::meter := List.replicate_succ
      rw [exposed]
      apply bitWordLookupWithin all
      change 1+1+(0+meter.length+0+3) ≤ 2*0+2*(address+1)+6
      simp only [meter,List.length_replicate]
      omega
    | cons cell cells =>
      let R := encodeSteinerUnaryBitCells cells
      let W := cell.map some
      have seek := bitWordLookupOne (bitWordLookupSelect (some true::meter) {live := W++none::R})
      have skip := bitWordLookupScan false cell R {count := meter}
      have later := ih cells
      have all := bitWordLookupThen (bitWordLookupThen seek skip) later
      have exposed : bitWordLookupTallies (address+1) = some true::meter := List.replicate_succ
      rw [encodeSteinerUnaryBitCells_cons,exposed,steinerUnaryBitWordLookupAnswer,List.getElem?_cons_succ]
      apply bitWordLookupWithin all
      change 1+(cell.length+1)+(2*R.length+2*address+6) ≤ 2*(W++none::R).length+2*(address+1)+6
      simp only [W,List.length_map,List.length_append,List.length_cons]
      omega

/-- A native read and its cleanup take linear time in the complete supplied frame. -/
def steinerUnaryBitWordLookupTime (size : ℕ) : ℕ := 3*size+5

/-- Read an exact binary word at a unary address, including empty or missing cells. -/
def steinerUnaryBitWordLookupMachine_run (cells : List (List Bool)) (address : ℕ) :
    let input := encodeSteinerUnaryBitWordLookup cells address
    TM2OutputsInTime steinerUnaryBitWordLookupMachine input (some (steinerUnaryBitWordLookupAnswer cells address))
      (steinerUnaryBitWordLookupTime input.length) := by
  let R := encodeSteinerUnaryBitCells cells
  let X := (encodeSteinerUnaryBitWordLookup cells address).length
  have size : X = address+R.length+1 := by
    change (bitWordLookupTallies address++none::R).length = _
    simp only [List.length_append,List.length_replicate,List.length_cons]
    omega
  have start := bitWordLookupAddress address R {}
  simp only [List.reverse_replicate,List.append_nil] at start
  have read := bitWordLookupSeek cells address
  have all := bitWordLookupThen start read
  change BitWordLookupRun (initList steinerUnaryBitWordLookupMachine (bitWordLookupTallies address++none::R))
    (haltList steinerUnaryBitWordLookupMachine (steinerUnaryBitWordLookupAnswer cells address)) (steinerUnaryBitWordLookupTime X)
  rw [bitWordLookupInit]
  apply bitWordLookupWithin all
  change address+1+(2*R.length+2*address+6) ≤ 3*X+5
  omega

/-- The row-major word reader has one uniform linear transition polynomial. -/
noncomputable def steinerUnaryBitWordLookupMachine_polytime :
    TM2ComputableInPolyTime
      (fun input : List (List Bool) × ℕ => encodeSteinerUnaryBitWordLookup input.1 input.2)
      id (fun input => steinerUnaryBitWordLookupAnswer input.1 input.2) where
  tm := steinerUnaryBitWordLookupMachine
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time := Polynomial.C 3*Polynomial.X+Polynomial.C 5
  outputsFun input := by
    simpa only [Equiv.refl,List.map_id_fun,id_eq,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X,
      steinerUnaryBitWordLookupTime] using steinerUnaryBitWordLookupMachine_run input.1 input.2

/-- The marked output fits within the encoded table, including its cell delimiters. -/
theorem steinerUnaryBitWordLookupAnswer_length_le (cells : List (List Bool)) (address : ℕ) :
    (steinerUnaryBitWordLookupAnswer cells address).length ≤ (encodeSteinerUnaryBitCells cells).length := by
  induction cells generalizing address with
  | nil => exact le_rfl
  | cons cell cells ih =>
    cases address with
    | zero =>
      simp only [steinerUnaryBitWordLookupAnswer,List.getElem?_cons_zero,encodeSteinerUnaryBitWordLookupOutput,
        encodeSteinerUnaryBitCells_cons,List.length_cons,List.length_map,List.length_append]
      omega
    | succ address =>
      rw [steinerUnaryBitWordLookupAnswer,List.getElem?_cons_succ,encodeSteinerUnaryBitCells_cons,List.length_append,List.length_cons]
      exact (ih address).trans (by omega)

end OnlineReachabilityPreservers
