import OnlineReachabilityPreservers.SteinerUnaryWeightedTraceFromZero
import OnlineReachabilityPreservers.SteinerStackMountedReturn

/-! Convert each unary price and accumulate the paid total during the same native scan. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev PriceSymbol := SteinerAlignmentSymbol
private def pricePaid : PriceSymbol := Sum.inr (true,false)
private def priceAbsent : PriceSymbol := Sum.inr (false,true)
private def priceRowEnd : PriceSymbol := Sum.inr (true,true)
private def priceBoundary : PriceSymbol := Sum.inr (false,false)
private def priceWordEnd : PriceSymbol := Sum.inl none
private def priceBit (bit : Bool) : PriceSymbol := Sum.inl (some bit)
private def priceTally : PriceSymbol := priceBit true
private def priceTallies (n : ℕ) : List PriceSymbol := List.replicate n priceTally

/-- The supplied optional prices are unary words on the same keys and with the same markers. -/
def encodeSteinerUnaryWeightedPrices {n : ℕ} (prices : List ((Fin n × Fin n) × Option ℕ)) : List SteinerAlignmentSymbol :=
  encodeSteinerUnaryWeightedInitialCosts (prices.map fun (arc,price) => (arc,price.map fun p => List.replicate p true))

/-- Return the exact binary price packets and the accumulated unary total. -/
def steinerUnaryWeightedPriceWordsAnswer {n : ℕ} (prices : List ((Fin n × Fin n) × Option ℕ)) : List SteinerAlignmentSymbol :=
  encodeSteinerUnaryWeightedInitialCosts (steinerWeightedPriceWords prices)++priceBoundary::
    priceTallies (steinerWeightedPriceTotal prices)

/-- The exact binary cost table ends at the reserved boundary before the unary sum. -/
theorem steinerUnaryWeightedPriceWordsAnswer_components {n : ℕ} (prices : List ((Fin n × Fin n) × Option ℕ)) :
    steinerUnaryWeightedPriceWordsAnswer prices = encodeSteinerUnaryWeightedInitialCosts (steinerWeightedPriceWords prices)++
      Sum.inr (false,false)::List.replicate (steinerWeightedPriceTotal prices) (Sum.inl (some true)) := rfl

private def priceKey {n : ℕ} (arc : Fin n × Fin n) : List PriceSymbol :=
  (encodeSteinerUnaryArcRows [steinerUnaryArcValues arc]).map Sum.inl

private def priceWord := encodeSteinerAlignmentWord

private def pricePacket {n : ℕ} (toWord : ℕ → List PriceSymbol) (packet : (Fin n × Fin n) × Option ℕ) : List PriceSymbol :=
  priceKey packet.1 ++ match packet.2 with
  | none => [priceAbsent,priceRowEnd]
  | some p => pricePaid::(toWord p++[priceWordEnd,priceRowEnd])

private theorem priceTallyWord (n : ℕ) : priceWord (List.replicate n true) = priceTallies n := by
  simp only [priceWord,encodeSteinerAlignmentWord,List.map_replicate,priceTallies,priceTally,priceBit]

private theorem priceInputShape {n : ℕ} (prices : List ((Fin n × Fin n) × Option ℕ)) :
    encodeSteinerUnaryWeightedPrices prices = prices.flatMap (pricePacket priceTallies) := by
  induction prices with
  | nil => rfl
  | cons packet prices ih =>
    obtain ⟨arc,paid⟩ := packet
    cases paid with
    | none =>
      change (priceKey arc++[priceAbsent,priceRowEnd])++encodeSteinerUnaryWeightedPrices prices = _
      rw [ih]
      rfl
    | some value =>
      change (priceKey arc++pricePaid::(priceWord (List.replicate value true)++[priceWordEnd,priceRowEnd]))++
        encodeSteinerUnaryWeightedPrices prices = _
      rw [ih,priceTallyWord]
      rfl

private theorem priceOutputShape {n : ℕ} (prices : List ((Fin n × Fin n) × Option ℕ)) :
    encodeSteinerUnaryWeightedInitialCosts (steinerWeightedPriceWords prices) =
      prices.flatMap (pricePacket (priceWord ∘ Nat.bits)) := by
  induction prices with
  | nil => rfl
  | cons packet prices ih =>
    obtain ⟨arc,paid⟩ := packet
    cases paid with
    | none =>
      change (priceKey arc++[priceAbsent,priceRowEnd])++encodeSteinerUnaryWeightedInitialCosts (steinerWeightedPriceWords prices) = _
      rw [ih]
      rfl
    | some value =>
      change (priceKey arc++pricePaid::(priceWord value.bits++[priceWordEnd,priceRowEnd]))++
        encodeSteinerUnaryWeightedInitialCosts (steinerWeightedPriceWords prices) = _
      rw [ih]
      rfl

/-- The table portion never uses the boundary that precedes the total. -/
theorem steinerUnaryWeightedPriceWords_boundary_fresh {n : ℕ} (prices : List ((Fin n × Fin n) × Option ℕ)) :
    Sum.inr (false,false) ∉ encodeSteinerUnaryWeightedInitialCosts (steinerWeightedPriceWords prices) := by
  rw [priceOutputShape]
  intro member
  obtain ⟨⟨arc,cost⟩,_,packet⟩ := List.mem_flatMap.mp member
  change priceBoundary ∈ pricePacket (priceWord ∘ Nat.bits) (arc,cost) at packet
  rcases List.mem_append.mp packet with key | rest
  · obtain ⟨raw,_,impossible⟩ := List.mem_map.mp key
    cases impossible
  · cases cost with
    | none => simp [priceBoundary,priceAbsent,priceRowEnd] at rest
    | some value =>
      rcases List.mem_cons.mp rest with paid | more
      · exact (by decide : priceBoundary ≠ pricePaid) paid
      · rcases List.mem_append.mp more with bits | last
        · obtain ⟨raw,_,impossible⟩ := List.mem_map.mp bits
          cases impossible
        · simp [priceBoundary,priceWordEnd,priceRowEnd] at last

private abbrev PriceChild := steinerUnaryBinaryWordMachine
private instance : Fintype PriceChild.Λ := PriceChild.ΛFin
private instance : Fintype PriceChild.σ := PriceChild.σFin

private inductive PriceMove where
  | copyWord | returnTotal | returnRows
  deriving DecidableEq

private instance : Fintype PriceMove where
  elems := {.copyWord,.returnTotal,.returnRows}
  complete := by intro part; cases part <;> simp

private inductive PriceLabel where
  | key | cost | move (part : PriceMove) | child (label : PriceChild.Λ)
  deriving Fintype

private inductive PricePort where
  | operand | reply | input | answer | archive | total
  deriving DecidableEq

private def priceSlot : PricePort → Fin 8
  | .operand => 0
  | .reply => 3
  | .input => 4
  | .answer => 5
  | .archive => 6
  | .total => 7

private abbrev PriceRegister := Option PriceSymbol × PriceChild.σ
private abbrev PriceCode := StackMachineTag.Program (Fin 8) PriceSymbol PriceLabel PriceRegister

private def priceInitial : PriceRegister := (none,PriceChild.initialState)
private def priceGoto (label : PriceLabel) : PriceCode := load (fun _ => priceInitial) (goto fun _ => label)
private def priceHalt : PriceCode := load (fun _ => priceInitial) halt
private def pricePop (port : PricePort) (rest : PriceCode) : PriceCode :=
  pop (priceSlot port) (fun _ seen => (seen,PriceChild.initialState)) rest
private def priceKeep (port : PricePort) (rest : PriceCode) : PriceCode :=
  push (priceSlot port) (fun r => r.1.getD priceWordEnd) rest
private def priceStamp (port : PricePort) (symbol : PriceSymbol) (rest : PriceCode) : PriceCode :=
  push (priceSlot port) (fun _ => symbol) rest

private def priceTag : StackMachineTag Bool PriceSymbol PriceChild.Λ PriceLabel PriceChild.σ PriceRegister where
  writeSymbol := priceBit
  readSymbol
    | .inl raw => raw
    | .inr _ => none
  writeRegister r := (none,r)
  readRegister := Prod.snd
  writeLabel := .child
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def priceEmbed : Fin 4 ↪ Fin 8 where
  toFun i := i.castLE (by decide)
  inj' := fun _ _ h => Fin.ext (congrArg (Fin.val : Fin 8 → ℕ) h)

private def priceChildStart : PriceLabel := .child PriceChild.main

private def priceSource : PriceMove → PricePort
  | .copyWord => .reply
  | .returnTotal => .total
  | .returnRows => .archive

private def priceDestination : PriceMove → PricePort
  | .copyWord => .archive
  | .returnTotal | .returnRows => .answer

private def priceEndMove : PriceMove → PriceCode
  | .copyWord => priceStamp .archive priceWordEnd (priceGoto .key)
  | .returnTotal => priceStamp .answer priceBoundary (priceGoto (.move .returnRows))
  | .returnRows => priceHalt

private def priceIsPaid : Option PriceSymbol → Bool
  | some (.inr (true,false)) => true
  | _ => false

private def priceIsWordEnd : Option PriceSymbol → Bool
  | some (.inl none) => true
  | _ => false

private def priceProgram : PriceLabel → PriceCode
  | .key => pricePop .input <|
    branch (fun r => r.1.isSome)
      (priceKeep .archive (branch (fun r => priceIsPaid r.1) (priceGoto .cost) (priceGoto .key)))
      (priceGoto (.move .returnTotal))
  | .cost => pricePop .input <|
    branch (fun r => r.1.isSome)
      (branch (fun r => priceIsWordEnd r.1) (priceGoto priceChildStart)
        (priceStamp .operand priceTally (priceStamp .total priceTally (priceGoto .cost))))
      priceHalt
  | .move part => pricePop (priceSource part) <|
    branch (fun r => r.1.isSome)
      (priceKeep (priceDestination part) (priceGoto (.move part))) (priceEndMove part)
  | .child label => StackIndexEmbedding.statement priceEmbed
    (priceTag.returningStatement (.move .copyWord) (PriceChild.m label))

/-- Convert the ordered optional unary costs natively and tally each paid cost once. -/
abbrev steinerUnaryWeightedPriceWordsMachine : FinTM2 where
  K := Fin 8
  k₀ := 4
  k₁ := 5
  Γ _ := PriceSymbol
  Λ := PriceLabel
  main := .key
  σ := PriceRegister
  initialState := priceInitial
  m := priceProgram

@[ext]
private structure PriceTapes where
  operand : List PriceSymbol := []
  reply : List PriceSymbol := []
  input : List PriceSymbol := []
  answer : List PriceSymbol := []
  archive : List PriceSymbol := []
  total : List PriceSymbol := []

private def priceGet (tapes : PriceTapes) : PricePort → List PriceSymbol
  | .operand => tapes.operand
  | .reply => tapes.reply
  | .input => tapes.input
  | .answer => tapes.answer
  | .archive => tapes.archive
  | .total => tapes.total

private def pricePut (tapes : PriceTapes) (port : PricePort) (word : List PriceSymbol) : PriceTapes :=
  match port with
  | .operand => {tapes with operand := word}
  | .reply => {tapes with reply := word}
  | .input => {tapes with input := word}
  | .answer => {tapes with answer := word}
  | .archive => {tapes with archive := word}
  | .total => {tapes with total := word}

private def priceStacks (tapes : PriceTapes) : Fin 8 → List PriceSymbol :=
  ![tapes.operand,[],[],tapes.reply,tapes.input,tapes.answer,tapes.archive,tapes.total]

private def priceCfg (label : Option PriceLabel) (tapes : PriceTapes) : steinerUnaryWeightedPriceWordsMachine.Cfg :=
  ⟨label,priceInitial,priceStacks tapes⟩

private abbrev PriceRun (a b : steinerUnaryWeightedPriceWordsMachine.Cfg) (time : ℕ) :=
  EvalsToInTime steinerUnaryWeightedPriceWordsMachine.step a (some b) time

private def priceOne {a b : steinerUnaryWeightedPriceWordsMachine.Cfg}
    (step : steinerUnaryWeightedPriceWordsMachine.step a = some b) : PriceRun a b 1 := ⟨⟨1,step⟩,le_rfl⟩

private def priceThen {a b c : steinerUnaryWeightedPriceWordsMachine.Cfg} {x y : ℕ}
    (first : PriceRun a b x) (next : PriceRun b c y) : PriceRun a c (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ first next

private def priceWithin {a b : steinerUnaryWeightedPriceWordsMachine.Cfg} {x y : ℕ}
    (run : PriceRun a b x) (fits : x ≤ y) : PriceRun a b y :=
  ⟨run.toEvalsTo,run.steps_le_m.trans fits⟩

private theorem priceRead (tapes : PriceTapes) (port : PricePort) :
    priceStacks tapes (priceSlot port) = priceGet tapes port := by
  cases port <;> rfl

private theorem priceWrite (tapes : PriceTapes) (port : PricePort) (word : List PriceSymbol) :
    Function.update (priceStacks tapes) (priceSlot port) word = priceStacks (pricePut tapes port word) := by
  cases port <;> funext i <;> fin_cases i <;> rfl

private theorem priceGetPut (tapes : PriceTapes) (port source : PricePort) (word : List PriceSymbol) :
    priceGet (pricePut tapes port word) source = if source = port then word else priceGet tapes source := by
  cases port <;> cases source <;> rfl

private theorem pricePutPut (tapes : PriceTapes) (port : PricePort) (a b : List PriceSymbol) :
    pricePut (pricePut tapes port a) port b = pricePut tapes port b := by
  cases port <;> rfl

private theorem pricePutsCommute (tapes : PriceTapes) (source target : PricePort) (apart : source ≠ target)
    (input output : List PriceSymbol) :
    pricePut (pricePut tapes source input) target output = pricePut (pricePut tapes target output) source input := by
  cases source <;> cases target <;> first | rfl | exact (apart rfl).elim

private theorem priceKeyOne (symbol : PriceSymbol) (tail archive total : List PriceSymbol) (ordinary : symbol ≠ pricePaid) :
    steinerUnaryWeightedPriceWordsMachine.step (priceCfg (some .key) {input := symbol::tail,archive := archive,total := total}) =
      some (priceCfg (some .key) {input := tail,archive := symbol::archive,total := total}) := by
  have no : priceIsPaid (some symbol) = false := by
    cases symbol with
    | inl raw => rfl
    | inr tag =>
      obtain ⟨first,second⟩ := tag
      cases first <;> cases second <;> first | rfl | exact (ordinary rfl).elim
  change some (TM2.stepAux (priceProgram .key) priceInitial
    (priceStacks {input := symbol::tail,archive := archive,total := total})) = _
  simp only [priceProgram,pricePop,priceKeep,TM2.stepAux,priceRead,priceWrite,pricePut,priceGet,
    List.head?_cons,List.tail_cons,Option.isSome_some,Option.getD_some,Bool.cond_true,no,Bool.cond_false]
  rfl

private theorem priceKeyPaid (tail archive total : List PriceSymbol) :
    steinerUnaryWeightedPriceWordsMachine.step (priceCfg (some .key) {input := pricePaid::tail,archive := archive,total := total}) =
      some (priceCfg (some .cost) {input := tail,archive := pricePaid::archive,total := total}) := by
  have yes : priceIsPaid (some pricePaid) = true := rfl
  change some (TM2.stepAux (priceProgram .key) priceInitial
    (priceStacks {input := pricePaid::tail,archive := archive,total := total})) = _
  simp only [priceProgram,pricePop,priceKeep,TM2.stepAux,priceRead,priceWrite,pricePut,priceGet,
    List.head?_cons,List.tail_cons,Option.isSome_some,Option.getD_some,yes,Bool.cond_true]
  rfl

private theorem priceKeyEnd (archive total : List PriceSymbol) :
    steinerUnaryWeightedPriceWordsMachine.step (priceCfg (some .key) {archive := archive,total := total}) =
      some (priceCfg (some (.move .returnTotal)) {archive := archive,total := total}) := by
  change some (TM2.stepAux (priceProgram .key) priceInitial (priceStacks {archive := archive,total := total})) = _
  simp only [priceProgram,pricePop,TM2.stepAux,priceRead,priceWrite,pricePut,priceGet,
    List.head?_nil,List.tail_nil,Option.isSome_none,Bool.cond_false]
  rfl

private theorem priceCostOne (tail archive operand total : List PriceSymbol) :
    steinerUnaryWeightedPriceWordsMachine.step
      (priceCfg (some .cost) {input := priceTally::tail,archive := archive,operand := operand,total := total}) =
      some (priceCfg (some .cost) {input := tail,archive := archive,operand := priceTally::operand,total := priceTally::total}) := by
  have no : priceIsWordEnd (some priceTally) = false := rfl
  change some (TM2.stepAux (priceProgram .cost) priceInitial
    (priceStacks {input := priceTally::tail,archive := archive,operand := operand,total := total})) = _
  simp only [priceProgram,pricePop,priceStamp,TM2.stepAux,priceRead,priceWrite,pricePut,priceGet,
    List.head?_cons,List.tail_cons,Option.isSome_some,Bool.cond_true,no,Bool.cond_false]
  rfl

private theorem priceCostEnd (tail archive operand total : List PriceSymbol) :
    steinerUnaryWeightedPriceWordsMachine.step
      (priceCfg (some .cost) {input := priceWordEnd::tail,archive := archive,operand := operand,total := total}) =
      some (priceCfg (some priceChildStart) {input := tail,archive := archive,operand := operand,total := total}) := by
  have yes : priceIsWordEnd (some priceWordEnd) = true := rfl
  change some (TM2.stepAux (priceProgram .cost) priceInitial
    (priceStacks {input := priceWordEnd::tail,archive := archive,operand := operand,total := total})) = _
  simp only [priceProgram,pricePop,TM2.stepAux,priceRead,priceWrite,pricePut,priceGet,
    List.head?_cons,List.tail_cons,Option.isSome_some,yes,Bool.cond_true]
  rfl

private theorem priceMovesApart (part : PriceMove) : priceSource part ≠ priceDestination part := by
  cases part <;> decide +revert

private def priceAfterMove : PriceMove → Option PriceLabel
  | .copyWord => some .key
  | .returnTotal => some (.move .returnRows)
  | .returnRows => none

private def priceCloseMove (part : PriceMove) (tapes : PriceTapes) : PriceTapes :=
  match part with
  | .copyWord => {tapes with archive := priceWordEnd::tapes.archive}
  | .returnTotal => {tapes with answer := priceBoundary::tapes.answer}
  | .returnRows => tapes

private theorem priceMoveOne (part : PriceMove) (symbol : PriceSymbol) (tail : List PriceSymbol)
    (tapes : PriceTapes) :
    steinerUnaryWeightedPriceWordsMachine.step (priceCfg (some (.move part)) (pricePut tapes (priceSource part) (symbol::tail))) =
      some (priceCfg (some (.move part))
        (pricePut (pricePut tapes (priceDestination part) (symbol::priceGet tapes (priceDestination part))) (priceSource part) tail)) := by
  change some (TM2.stepAux (priceProgram (.move part)) priceInitial
    (priceStacks (pricePut tapes (priceSource part) (symbol::tail)))) = _
  simp only [priceProgram,pricePop,priceKeep,TM2.stepAux,priceRead,priceWrite,priceGetPut,pricePutPut,ite_true,
    List.head?_cons,List.tail_cons,Option.isSome_some,Option.getD_some,Bool.cond_true]
  rw [ite_eq_right (Ne.symm (priceMovesApart part)),pricePutsCommute _ _ _ (priceMovesApart part)]
  rfl

private theorem priceMoveEnd (part : PriceMove) (tapes : PriceTapes) :
    steinerUnaryWeightedPriceWordsMachine.step (priceCfg (some (.move part)) (pricePut tapes (priceSource part) [])) =
      some (priceCfg (priceAfterMove part) (priceCloseMove part (pricePut tapes (priceSource part) []))) := by
  change some (TM2.stepAux (priceProgram (.move part)) priceInitial (priceStacks (pricePut tapes (priceSource part) []))) = _
  simp only [priceProgram,pricePop,TM2.stepAux,priceRead,priceWrite,priceGetPut,pricePutPut,ite_true,
    List.head?_nil,List.tail_nil,Option.isSome_none,Bool.cond_false]
  cases part <;> simp only [priceEndMove,priceStamp,priceRead,priceWrite,TM2.stepAux,priceGet,pricePut,priceSource] <;> rfl

private def priceMove (part : PriceMove) (data : List PriceSymbol) (tapes : PriceTapes) :
    PriceRun (priceCfg (some (.move part)) (pricePut tapes (priceSource part) data))
      (priceCfg (priceAfterMove part) (priceCloseMove part (pricePut
        (pricePut tapes (priceDestination part) (data.reverse++priceGet tapes (priceDestination part))) (priceSource part) [])))
      (data.length+1) := by
  induction data generalizing tapes with
  | nil =>
    have unchanged : pricePut tapes (priceDestination part) (priceGet tapes (priceDestination part)) = tapes := by cases part <;> rfl
    rw [List.reverse_nil,List.nil_append,unchanged]
    exact priceOne (priceMoveEnd part tapes)
  | cons symbol data ih =>
    let D := priceDestination part
    have first := priceOne (priceMoveOne part symbol data tapes)
    have rest := ih (pricePut tapes D (symbol::priceGet tapes D))
    have all := priceThen first rest
    simpa only [D,priceGetPut,pricePutPut,ite_true,List.reverse_cons,List.length_cons,Nat.add_comm,List.append_assoc,
      List.singleton_append] using all

private def priceCopyKeys (word tail archive total : List PriceSymbol) (ordinary : ∀ s ∈ word, s ≠ pricePaid) :
    PriceRun (priceCfg (some .key) {input := word++tail,archive := archive,total := total})
      (priceCfg (some .key) {input := tail,archive := word.reverse++archive,total := total}) word.length := by
  induction word generalizing archive with
  | nil => exact ⟨⟨0,rfl⟩,le_rfl⟩
  | cons s word ih =>
    have first := priceOne (priceKeyOne s (word++tail) archive total (ordinary s List.mem_cons_self))
    have all := priceThen first (ih (s::archive) (fun t mem => ordinary t (List.mem_cons_of_mem _ mem)))
    simpa only [List.cons_append,List.reverse_cons,List.length_cons,List.append_assoc,List.singleton_append,List.nil_append,
      Nat.add_comm] using all

private theorem priceTalliesSucc (n : ℕ) : priceTallies n++[priceTally] = priceTallies (n+1) := by
  simp only [priceTallies,List.replicate_add,List.replicate_one]

private theorem priceTalliesLength (n : ℕ) : (priceTallies n).length = n := List.length_replicate ..

private theorem priceTalliesReverse (n : ℕ) : (priceTallies n).reverse = priceTallies n := List.reverse_replicate ..

private def priceReadCost (value : ℕ) (tail archive operand total : List PriceSymbol) :
    PriceRun (priceCfg (some .cost) {input := priceTallies value++priceWordEnd::tail,archive := archive,operand := operand,total := total})
      (priceCfg (some priceChildStart) {
        input := tail
        archive := archive
        operand := priceTallies value++operand
        total := priceTallies value++total}) (value+1) := by
  induction value generalizing operand total with
  | zero => exact priceOne (priceCostEnd tail archive operand total)
  | succ value ih =>
    have first := priceOne (priceCostOne (priceTallies value++priceWordEnd::tail) archive operand total)
    have all := priceThen first (ih (priceTally::operand) (priceTally::total))
    have add (rest : List PriceSymbol) : priceTallies value++priceTally::rest = priceTallies (value+1)++rest := by
      rw [← List.singleton_append,← List.append_assoc,priceTalliesSucc]
    rw [add,add] at all
    simpa only [priceTallies,List.replicate_succ,List.cons_append,Nat.add_left_comm,Nat.add_assoc] using all

private theorem priceKeyOrdinary {n : ℕ} (arc : Fin n × Fin n) : ∀ s ∈ priceKey arc, s ≠ pricePaid := by
  intro s member
  obtain ⟨raw,_,rfl⟩ := List.mem_map.mp member
  intro impossible
  cases impossible

private theorem priceInit (word : List PriceSymbol) :
    initList steinerUnaryWeightedPriceWordsMachine word = priceCfg (some .key) {input := word} := by
  apply congrArg (fun stk : Fin 8 → List PriceSymbol => (⟨some .key,priceInitial,stk⟩ : steinerUnaryWeightedPriceWordsMachine.Cfg))
  funext i
  fin_cases i <;> rfl

private theorem priceDone (word : List PriceSymbol) :
    haltList steinerUnaryWeightedPriceWordsMachine word = priceCfg none {answer := word} := by
  apply congrArg (fun stk : Fin 8 → List PriceSymbol => (⟨none,priceInitial,stk⟩ : steinerUnaryWeightedPriceWordsMachine.Cfg))
  funext i
  fin_cases i <;> rfl

private theorem pricePassive (input archive total : List PriceSymbol) (i : Fin 4) :
    priceStacks {input := input,archive := archive,total := total} (priceEmbed i) = [] := by
  fin_cases i <;> rfl

private theorem priceMount (input archive total : List PriceSymbol) (port : Fin 4) (host : PricePort)
    (same : priceEmbed port = priceSlot host) (word : List Bool) (cfg : PriceChild.Cfg)
    (label : PriceLabel) (atLabel : (priceTag.returningConfiguration (.move .copyWord) cfg).l = some label)
    (atRegister : priceTag.writeRegister cfg.var = priceInitial)
    (atTapes : ∀ i, cfg.stk i = if i = port then word else []) :
    StackIndexEmbedding.mountedReturn priceEmbed priceTag (.move .copyWord)
        (priceStacks {input := input,archive := archive,total := total}) cfg =
      priceCfg (some label) (pricePut {input := input,archive := archive,total := total} host (priceWord word)) := by
  rw [StackIndexEmbedding.mountedReturn_mappedSingleton priceEmbed priceTag (.move .copyWord) _
    (pricePassive input archive total) cfg port word label _ atLabel atRegister atTapes,same,priceWrite]
  rfl

private noncomputable def priceRunWord (value : ℕ) (input archive total : List PriceSymbol) :
    PriceRun (priceCfg (some priceChildStart) {input := input,archive := archive,total := total,operand := priceTallies value})
      (priceCfg (some (.move .copyWord)) {input := input,archive := archive,total := total,reply := priceWord value.bits}) (4*value+2) := by
  have first := priceMount input archive total 0 .operand rfl (encodeSteinerUnaryProductCount value)
    (initList PriceChild (encodeSteinerUnaryProductCount value)) priceChildStart rfl rfl (fun _ => rfl)
  have last := priceMount input archive total 3 .reply rfl value.bits
    (haltList PriceChild value.bits) (.move .copyWord) rfl rfl (fun _ => rfl)
  have lifted := StackIndexEmbedding.mountedReturn_run priceEmbed priceTag (.move .copyWord)
    (priceStacks {input := input,archive := archive,total := total})
    (base := PriceChild.m) (host := priceProgram) (fun _ => rfl) (steinerUnaryBinaryWordMachine_run value)
  rw [first,last] at lifted
  simp only [pricePut,encodeSteinerUnaryProductCount,priceTallyWord] at lifted
  exact lifted

private theorem priceWordLength (w : List Bool) : (priceWord w).length = w.length :=
  List.length_map ..

private theorem priceWordFits (n : ℕ) : (priceWord n.bits).length ≤ n := by
  rw [priceWordLength,Nat.size_eq_bits_len]
  exact Nat.size_le.mpr Nat.lt_two_pow_self

private theorem priceTalliesAdd (left right : ℕ) :
    priceTallies left++priceTallies right = priceTallies (left+right) := by
  simp only [priceTallies,List.replicate_add]

private def priceTotalPacket {n : ℕ} (packet : (Fin n × Fin n) × Option ℕ) : ℕ := packet.2.getD 0

private noncomputable def priceRunRow {n : ℕ} (arc : Fin n × Fin n) (price : Option ℕ) (tail archive : List PriceSymbol) (total : ℕ) :
    PriceRun (priceCfg (some .key) {input := pricePacket priceTallies (arc,price)++tail,archive := archive,total := priceTallies total})
      (priceCfg (some .key) {
        input := tail
        archive := (pricePacket (priceWord ∘ Nat.bits) (arc,price)).reverse++archive
        total := priceTallies (priceTotalPacket (arc,price)+total)}) (6*(pricePacket priceTallies (arc,price)).length) := by
  cases price with
  | none =>
    let row := priceKey arc++[priceAbsent,priceRowEnd]
    have ordinary : ∀ s ∈ row, s ≠ pricePaid := by
      intro s member
      rcases List.mem_append.mp member with key | mark
      · exact priceKeyOrdinary arc s key
      · rcases List.mem_cons.mp mark with rfl | mark
        · decide
        · obtain rfl := List.mem_singleton.mp mark
          decide
    have run := priceCopyKeys row tail archive (priceTallies total) ordinary
    change PriceRun _ (priceCfg (some .key) {input := tail,archive := row.reverse++archive,total := priceTallies (0+total)})
      (6*row.length)
    rw [Nat.zero_add]
    exact priceWithin run (by omega)
  | some value =>
    let key := priceKey arc
    let word := priceWord value.bits
    let next := priceRowEnd::tail
    let archived := pricePaid::(key.reverse++archive)
    let sum := priceTallies (value+total)
    have keys := priceCopyKeys key (pricePaid::(priceTallies value++priceWordEnd::next)) archive (priceTallies total)
      (priceKeyOrdinary arc)
    have tag := priceOne (priceKeyPaid (priceTallies value++priceWordEnd::next) (key.reverse++archive) (priceTallies total))
    have tallies := priceReadCost value next archived [] (priceTallies total)
    rw [List.append_nil,priceTalliesAdd] at tallies
    have convert := priceRunWord value next archived sum
    have copy := priceMove .copyWord word {input := next,archive := archived,total := sum}
    simp only [priceSource,priceDestination,priceAfterMove,priceCloseMove,pricePut,priceGet] at copy
    have closeRow := priceCopyKeys [priceRowEnd] tail (priceWordEnd::(word.reverse++archived)) sum (by
      intro s member
      obtain rfl := List.mem_singleton.mp member
      decide)
    have run := priceThen (priceThen (priceThen (priceThen (priceThen keys tag) tallies) convert) copy) closeRow
    apply priceWithin
    · simpa only [pricePacket,priceTotalPacket,Function.comp_apply,Option.getD_some,List.append_assoc,List.cons_append,
        List.nil_append,List.reverse_append,List.reverse_cons,List.reverse_nil,List.singleton_append,key,word,next,archived,sum] using run
    · have wordFits := priceWordFits value
      simp only [pricePacket,List.length_append,List.length_cons,List.length_nil,priceTalliesLength]
      omega

private theorem priceTotalCons {n : ℕ} (packet : (Fin n × Fin n) × Option ℕ)
    (prices : List ((Fin n × Fin n) × Option ℕ)) :
    steinerWeightedPriceTotal (packet::prices) = priceTotalPacket packet+steinerWeightedPriceTotal prices := rfl

private noncomputable def priceRunRows {n : ℕ} (prices : List ((Fin n × Fin n) × Option ℕ))
    (tail archive : List PriceSymbol) (total : ℕ) :
    PriceRun (priceCfg (some .key) {
        input := prices.flatMap (pricePacket priceTallies)++tail
        archive := archive
        total := priceTallies total})
      (priceCfg (some .key) {
        input := tail
        archive := (prices.flatMap (pricePacket (priceWord ∘ Nat.bits))).reverse++archive
        total := priceTallies (steinerWeightedPriceTotal prices+total)})
      (6*(prices.flatMap (pricePacket priceTallies)).length) := by
  induction prices generalizing archive total with
  | nil =>
    change PriceRun _ (priceCfg (some .key) {input := tail,archive := archive,total := priceTallies (0+total)}) 0
    rw [Nat.zero_add]
    exact ⟨⟨0,rfl⟩,le_rfl⟩
  | cons packet prices ih =>
    obtain ⟨arc,price⟩ := packet
    have first := priceRunRow arc price (prices.flatMap (pricePacket priceTallies)++tail) archive total
    have next := ih ((pricePacket (priceWord ∘ Nat.bits) (arc,price)).reverse++archive) (priceTotalPacket (arc,price)+total)
    simpa only [List.flatMap_cons,List.reverse_append,List.append_assoc,List.length_append,Nat.mul_add,priceTotalCons,
      Nat.add_left_comm,Nat.add_assoc] using priceThen first next

private theorem priceLengths {n : ℕ} (prices : List ((Fin n × Fin n) × Option ℕ)) :
    (prices.flatMap (pricePacket (priceWord ∘ Nat.bits))).length ≤ (prices.flatMap (pricePacket priceTallies)).length ∧
    steinerWeightedPriceTotal prices ≤ (prices.flatMap (pricePacket priceTallies)).length := by
  induction prices with
  | nil => exact ⟨le_rfl,le_rfl⟩
  | cons packet prices ih =>
    obtain ⟨arc,price⟩ := packet
    have row : (pricePacket (priceWord ∘ Nat.bits) (arc,price)).length ≤ (pricePacket priceTallies (arc,price)).length ∧
        priceTotalPacket (arc,price) ≤ (pricePacket priceTallies (arc,price)).length := by
      cases price with
      | none =>
        refine ⟨le_rfl,?_⟩
        exact Nat.zero_le _
      | some value =>
        have fits := priceWordFits value
        simp only [pricePacket,priceTotalPacket,Function.comp_apply,Option.getD_some,List.length_append,List.length_cons,
          List.length_nil,priceTalliesLength]
        omega
    simp only [List.flatMap_cons,List.length_append,priceTotalCons]
    exact ⟨Nat.add_le_add row.1 ih.1,Nat.add_le_add row.2 ih.2⟩

/-- The binary table and the unary total each fit within the supplied price frame length. -/
theorem steinerUnaryWeightedPriceWords_size_le {n : ℕ} (prices : List ((Fin n × Fin n) × Option ℕ)) :
    (encodeSteinerUnaryWeightedInitialCosts (steinerWeightedPriceWords prices)).length ≤
      (encodeSteinerUnaryWeightedPrices prices).length ∧
    steinerWeightedPriceTotal prices ≤ (encodeSteinerUnaryWeightedPrices prices).length := by
  rw [priceOutputShape,priceInputShape]
  exact priceLengths prices

/-- A bounded price table has polynomial-size unary framing in its vertex, row, and maximum-price counts. -/
theorem encodeSteinerUnaryWeightedPrices_length_le {n : ℕ}
    (prices : List ((Fin n × Fin n) × Option ℕ)) (maximum : ℕ) (bound : ∀ packet ∈ prices, packet.2.getD 0 ≤ maximum) :
    (encodeSteinerUnaryWeightedPrices prices).length ≤ prices.length*(2*n+maximum+5) := by
  rw [priceInputShape]
  induction prices with
  | nil => simp
  | cons packet prices ih =>
    obtain ⟨arc,paid⟩ := packet
    have keyFits : (priceKey arc).length ≤ 2*n+2 := by
      have left := arc.1.isLt
      have right := arc.2.isLt
      rw [priceKey,steinerUnaryArcValues,encodeSteinerUnaryArcRows_cons]
      have empty : encodeSteinerUnaryArcRows [] = [] := rfl
      simp only [empty,List.length_map,List.length_append,List.length_replicate,List.length_cons,List.length_nil]
      omega
    have fits := bound (arc,paid) List.mem_cons_self
    have row : (pricePacket priceTallies (arc,paid)).length ≤ 2*n+maximum+5 := by
      cases paid <;> simp only [pricePacket,Option.getD_some,Option.getD_none,List.length_append,List.length_cons,
        List.length_nil,priceTalliesLength] at fits ⊢ <;> omega
    have rest := ih (fun packet appears => bound packet (List.mem_cons_of_mem _ appears))
    simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

/-- The output combines a no-longer table with the unary total, and one distinct boundary. -/
theorem steinerUnaryWeightedPriceWordsAnswer_length_le {n : ℕ} (prices : List ((Fin n × Fin n) × Option ℕ)) :
    (steinerUnaryWeightedPriceWordsAnswer prices).length ≤ 2*(encodeSteinerUnaryWeightedPrices prices).length+1 := by
  have bound := priceLengths prices
  simp only [steinerUnaryWeightedPriceWordsAnswer,priceOutputShape,priceInputShape,List.length_append,List.length_cons,priceTalliesLength]
  omega

/-- The exact binary cost packets and their unary total are returned within a linear clock. -/
noncomputable def steinerUnaryWeightedPriceWordsMachine_run {n : ℕ} (prices : List ((Fin n × Fin n) × Option ℕ)) :
    let input := encodeSteinerUnaryWeightedPrices prices
    TM2OutputsInTime steinerUnaryWeightedPriceWordsMachine input
      (some (steinerUnaryWeightedPriceWordsAnswer prices)) (8*input.length+3) := by
  let rows := prices.flatMap (pricePacket (priceWord ∘ Nat.bits))
  let total := steinerWeightedPriceTotal prices
  have input := priceRunRows prices [] [] 0
  simp only [List.append_nil,Nat.add_zero] at input
  have after := priceOne (priceKeyEnd rows.reverse (priceTallies total))
  have count := priceMove .returnTotal (priceTallies total) {archive := rows.reverse}
  have output := priceMove .returnRows rows.reverse {answer := priceBoundary::priceTallies total}
  simp only [priceSource,priceDestination,priceAfterMove,priceCloseMove,pricePut,priceGet,List.append_nil,priceTalliesReverse,
    priceTalliesLength,List.reverse_reverse,List.length_reverse] at count output
  have all := priceThen (priceThen (priceThen input after) count) output
  change PriceRun (initList _ _) (haltList _ _) _
  rw [priceInit,priceDone,priceInputShape,steinerUnaryWeightedPriceWordsAnswer,priceOutputShape]
  apply priceWithin all
  obtain ⟨outFits,totalFits⟩ := priceLengths prices
  change rows.length ≤ _ at outFits
  change total ≤ _ at totalFits
  omega

/-- Native price preparation is polynomial in the supplied unary price frame. -/
noncomputable def steinerUnaryWeightedPriceWordsMachine_polytime :
    TM2ComputableInPolyTime
      (fun request : Σ n : ℕ, List ((Fin n × Fin n) × Option ℕ) => encodeSteinerUnaryWeightedPrices request.2)
      id (fun request => steinerUnaryWeightedPriceWordsAnswer request.2) where
  tm := steinerUnaryWeightedPriceWordsMachine
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time := Polynomial.C 8*Polynomial.X+Polynomial.C 3
  outputsFun request := by
    rcases request with ⟨n,prices⟩
    simpa only [Equiv.refl,id_eq,List.map_id_fun,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X]
      using steinerUnaryWeightedPriceWordsMachine_run prices

end OnlineReachabilityPreservers
