import OnlineReachabilityPreservers.SteinerUnaryBitWordIncrementMachine
import OnlineReachabilityPreservers.SteinerUnaryLoadAddressMachine

/-! Increment the exact binary load at a row-major address with the original unary factor frame. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

/-- The increment consumes the same two factors, column and table as the row-major read. -/
def encodeSteinerUnaryLoadIncrement (cells : List (List Bool)) (base row column : ℕ) : List (Option Bool) :=
  encodeSteinerUnaryLoadAddress cells base row column

/-- Return the complete table after updating the cell at the exact row-major address. -/
def steinerUnaryLoadIncrementAnswer (cells : List (List Bool)) (base row column : ℕ) : List (Option Bool) :=
  steinerUnaryBitWordIncrementAnswer cells (column+base*row)

/-- The exact new table agrees with the metered update on the corresponding binary indices. -/
theorem steinerUnaryLoadIncrementAnswer_binary (cells : List (List Bool)) (base row column : List Bool) :
    steinerUnaryLoadIncrementAnswer cells (binaryWordValue base) (binaryWordValue row) (binaryWordValue column) =
      encodeSteinerUnaryBitCells (bumpBinaryThinLoadWithWork cells base row column).1 := by
  rw [steinerIncrementBitLoadCell_binary]
  rfl

/-- A replacement preserves the full input table's delimited size. -/
theorem steinerUnaryLoadIncrementAnswer_length (cells : List (List Bool)) (base row column : ℕ) :
    (steinerUnaryLoadIncrementAnswer cells base row column).length = (encodeSteinerUnaryBitCells cells).length :=
  steinerIncrementBitLoadCell_length (column+base*row)

private abbrev LoadIncrementSymbol := Option Bool
private abbrev LoadIncrementMultiply := steinerUnaryFactorProductMachine
private abbrev LoadIncrementUpdate := steinerUnaryBitWordIncrementMachine
private instance : Fintype LoadIncrementMultiply.Λ := LoadIncrementMultiply.ΛFin
private instance : Fintype LoadIncrementMultiply.σ := LoadIncrementMultiply.σFin
private instance : Fintype LoadIncrementUpdate.Λ := LoadIncrementUpdate.ΛFin
private instance : Fintype LoadIncrementUpdate.σ := LoadIncrementUpdate.σFin

private inductive LoadIncrementMove where
  | archiveLookup | feedFactors | archiveProduct | feedLookup | feedProduct
  deriving DecidableEq

private instance : Fintype LoadIncrementMove where
  elems := {.archiveLookup,.feedFactors,.archiveProduct,.feedLookup,.feedProduct}
  complete := by intro part; cases part <;> simp

private inductive LoadIncrementLabel where
  | input | move (part : LoadIncrementMove) | finish
  | multiply (label : LoadIncrementMultiply.Λ) | update (label : LoadIncrementUpdate.Λ)
  deriving Fintype

private inductive LoadIncrementPort where
  | live | output | product | archive | lookup
  deriving DecidableEq

private def loadIncrementSlot : LoadIncrementPort → Fin 9
  | .live => 0
  | .output => 3
  | .product => 4
  | .archive => 7
  | .lookup => 8

private abbrev LoadIncrementRegister := Option LoadIncrementSymbol × LoadIncrementMultiply.σ × LoadIncrementUpdate.σ
private abbrev LoadIncrementCode := StackMachineTag.Program (Fin 9) LoadIncrementSymbol LoadIncrementLabel LoadIncrementRegister

private def loadIncrementInitial : LoadIncrementRegister := (none,LoadIncrementMultiply.initialState,LoadIncrementUpdate.initialState)
private def loadIncrementNext (label : LoadIncrementLabel) : LoadIncrementCode := load (fun _ => loadIncrementInitial) (goto fun _ => label)
private def loadIncrementStop : LoadIncrementCode := load (fun _ => loadIncrementInitial) halt
private def loadIncrementPop (port : LoadIncrementPort) (rest : LoadIncrementCode) : LoadIncrementCode :=
  pop (loadIncrementSlot port) (fun _ word => (word,LoadIncrementMultiply.initialState,LoadIncrementUpdate.initialState)) rest

private def loadIncrementKeep (ports : List LoadIncrementPort) (rest : LoadIncrementCode) : LoadIncrementCode :=
  ports.foldr (fun port code => push (loadIncrementSlot port) (fun r => r.1.getD none) code) rest

private def loadIncrementMultiplyStart : LoadIncrementLabel := .multiply LoadIncrementMultiply.main
private def loadIncrementUpdateStart : LoadIncrementLabel := .update LoadIncrementUpdate.main

private def loadIncrementMoveFrom : LoadIncrementMove → LoadIncrementPort
  | .archiveLookup => .live
  | .archiveProduct => .product
  | .feedFactors | .feedProduct => .archive
  | .feedLookup => .lookup

private def loadIncrementMoveTo : LoadIncrementMove → List LoadIncrementPort
  | .archiveLookup => [.lookup]
  | .archiveProduct => [.archive]
  | .feedFactors | .feedLookup | .feedProduct => [.live]

private def loadIncrementMoveNext : LoadIncrementMove → Option LoadIncrementLabel
  | .archiveLookup => some (.move .feedFactors)
  | .feedFactors => some loadIncrementMultiplyStart
  | .archiveProduct => some (.move .feedLookup)
  | .feedLookup => some (.move .feedProduct)
  | .feedProduct => some loadIncrementUpdateStart

private def loadIncrementMoveEnd (part : LoadIncrementMove) : LoadIncrementCode :=
  (loadIncrementMoveNext part).elim loadIncrementStop loadIncrementNext

private def loadIncrementMultiplyTag :
    StackMachineTag Bool LoadIncrementSymbol LoadIncrementMultiply.Λ LoadIncrementLabel
      LoadIncrementMultiply.σ LoadIncrementRegister where
  writeSymbol := some
  readSymbol := id
  writeRegister r := (none,r,LoadIncrementUpdate.initialState)
  readRegister r := r.2.1
  writeLabel := .multiply
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def loadIncrementUpdateTag :
    StackMachineTag LoadIncrementSymbol LoadIncrementSymbol LoadIncrementUpdate.Λ LoadIncrementLabel
      LoadIncrementUpdate.σ LoadIncrementRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister r := (none,LoadIncrementMultiply.initialState,r)
  readRegister r := r.2.2
  writeLabel := .update
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def loadIncrementSlots {k : ℕ} (upper : k ≤ 9) : Fin k ↪ Fin 9 where
  toFun i := ⟨i.val,i.isLt.trans_le upper⟩
  inj' := fun _ _ same => Fin.ext (congrArg (Fin.val : Fin 9 → ℕ) same)

private def loadIncrementMultiplySlots : Fin 7 ↪ Fin 9 := loadIncrementSlots (by decide)
private def loadIncrementUpdateSlots : Fin 4 ↪ Fin 9 := loadIncrementSlots (by decide)

private def loadIncrementMultiplyCode : LoadIncrementLabel →
    StackMachineTag.Program (Fin 7) LoadIncrementSymbol LoadIncrementLabel LoadIncrementRegister
  | .multiply label => loadIncrementMultiplyTag.returningStatement (.move .archiveProduct) (LoadIncrementMultiply.m label)
  | _ => halt

private def loadIncrementUpdateCode : LoadIncrementLabel →
    StackMachineTag.Program (Fin 4) LoadIncrementSymbol LoadIncrementLabel LoadIncrementRegister
  | .update label => loadIncrementUpdateTag.returningStatement .finish (LoadIncrementUpdate.m label)
  | _ => halt

private def loadIncrementProgram : LoadIncrementLabel → LoadIncrementCode
  | .input => loadIncrementPop .live <|
      branch (fun r => decide (r.1 = some none)) (loadIncrementNext (.move .archiveLookup))
        (loadIncrementKeep [.archive] (loadIncrementNext .input))
  | .move part => loadIncrementPop (loadIncrementMoveFrom part) <|
      branch (fun r => r.1.isSome) (loadIncrementKeep (loadIncrementMoveTo part) (loadIncrementNext (.move part))) (loadIncrementMoveEnd part)
  | .multiply label => StackIndexEmbedding.statement loadIncrementMultiplySlots (loadIncrementMultiplyCode (.multiply label))
  | .update label => StackIndexEmbedding.statement loadIncrementUpdateSlots (loadIncrementUpdateCode (.update label))
  | .finish => loadIncrementStop

/-- Multiply the unary factors and increment the cell at the product plus the column. -/
abbrev steinerUnaryLoadIncrementMachine : FinTM2 where
  K := Fin 9
  k₀ := 0
  k₁ := 3
  Γ _ := LoadIncrementSymbol
  Λ := LoadIncrementLabel
  main := .input
  σ := LoadIncrementRegister
  initialState := loadIncrementInitial
  m := loadIncrementProgram

@[ext]
private structure LoadIncrementWords where
  live : List LoadIncrementSymbol := []
  output : List LoadIncrementSymbol := []
  product : List LoadIncrementSymbol := []
  archive : List LoadIncrementSymbol := []
  lookup : List LoadIncrementSymbol := []

private def loadIncrementGet (words : LoadIncrementWords) : LoadIncrementPort → List LoadIncrementSymbol
  | .live => words.live
  | .output => words.output
  | .product => words.product
  | .archive => words.archive
  | .lookup => words.lookup

private def loadIncrementPut (words : LoadIncrementWords) (port : LoadIncrementPort) (word : List LoadIncrementSymbol) : LoadIncrementWords :=
  match port with
  | .live => {words with live := word}
  | .output => {words with output := word}
  | .product => {words with product := word}
  | .archive => {words with archive := word}
  | .lookup => {words with lookup := word}

private def loadIncrementTapes (words : LoadIncrementWords) (i : Fin 9) : List LoadIncrementSymbol :=
  if i = 0 then words.live else if i = 3 then words.output else if i = 4 then words.product else if i = 7 then words.archive
  else if i = 8 then words.lookup else []

private def loadIncrementCfg (label : Option LoadIncrementLabel) (words : LoadIncrementWords) : steinerUnaryLoadIncrementMachine.Cfg :=
  ⟨label,loadIncrementInitial,loadIncrementTapes words⟩

private abbrev LoadIncrementRun (a b : steinerUnaryLoadIncrementMachine.Cfg) (time : ℕ) :=
  EvalsToInTime steinerUnaryLoadIncrementMachine.step a (some b) time

private def loadIncrementOne {a b : steinerUnaryLoadIncrementMachine.Cfg}
    (step : steinerUnaryLoadIncrementMachine.step a = some b) : LoadIncrementRun a b 1 :=
  ⟨⟨1,step⟩,le_rfl⟩

private def loadIncrementThen {a b c : steinerUnaryLoadIncrementMachine.Cfg} {x y : ℕ}
    (first : LoadIncrementRun a b x) (second : LoadIncrementRun b c y) : LoadIncrementRun a c (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ first second

private def loadIncrementWithin {a b : steinerUnaryLoadIncrementMachine.Cfg} {x y : ℕ}
    (run : LoadIncrementRun a b x) (fits : x ≤ y) : LoadIncrementRun a b y := ⟨run.toEvalsTo,run.steps_le_m.trans fits⟩

private theorem loadIncrementRead (words : LoadIncrementWords) (port : LoadIncrementPort) :
    loadIncrementTapes words (loadIncrementSlot port) = loadIncrementGet words port := by
  cases port <;> rfl

private theorem loadIncrementWrite (words : LoadIncrementWords) (port : LoadIncrementPort) (data : List LoadIncrementSymbol) :
    Function.update (loadIncrementTapes words) (loadIncrementSlot port) data =
      loadIncrementTapes (loadIncrementPut words port data) := by
  cases port <;> funext i <;> fin_cases i <;> rfl

private theorem loadIncrementGetPut (words : LoadIncrementWords) (port read : LoadIncrementPort) (data : List LoadIncrementSymbol) :
    loadIncrementGet (loadIncrementPut words port data) read = if read = port then data else loadIncrementGet words read := by
  cases port <;> cases read <;> rfl

private theorem loadIncrementPutPut (words : LoadIncrementWords) (port : LoadIncrementPort)
    (first second : List LoadIncrementSymbol) :
    loadIncrementPut (loadIncrementPut words port first) port second = loadIncrementPut words port second := by
  cases port <;> rfl

private theorem loadIncrementWordsEq {a b : LoadIncrementWords} (equal : ∀ port, loadIncrementGet a port = loadIncrementGet b port) :
    a = b :=
  LoadIncrementWords.ext (equal .live) (equal .output) (equal .product) (equal .archive) (equal .lookup)

private def loadIncrementPrepend (ports : List LoadIncrementPort) (data : List LoadIncrementSymbol)
    (words : LoadIncrementWords) : LoadIncrementWords :=
  ports.foldl (fun ws port => loadIncrementPut ws port (data++loadIncrementGet ws port)) words

private theorem loadIncrementPrependRead (ports : List LoadIncrementPort) (unique : ports.Nodup)
    (data : List LoadIncrementSymbol) (words : LoadIncrementWords) (port : LoadIncrementPort) :
    loadIncrementGet (loadIncrementPrepend ports data words) port =
      if port ∈ ports then data++loadIncrementGet words port else loadIncrementGet words port := by
  induction ports generalizing words with
  | nil => simp [loadIncrementPrepend]
  | cons first rest ih =>
    let next := loadIncrementPut words first (data++loadIncrementGet words first)
    have separate := List.nodup_cons.mp unique
    change loadIncrementGet (loadIncrementPrepend rest data next) port =
      if port ∈ first::rest then data++loadIncrementGet words port else loadIncrementGet words port
    rw [ih separate.2,loadIncrementGetPut]
    by_cases same : port = first
    · subst port; simp [separate.1]
    · simp [same,List.mem_cons]

private theorem loadIncrementPrependEmpty (ports : List LoadIncrementPort) (unique : ports.Nodup) (words : LoadIncrementWords) :
    loadIncrementPrepend ports [] words = words := by
  apply loadIncrementWordsEq
  intro port
  simp only [loadIncrementPrependRead ports unique,List.nil_append,ite_self]

private theorem loadIncrementPrependAppend (ports : List LoadIncrementPort) (unique : ports.Nodup)
    (first second : List LoadIncrementSymbol) (words : LoadIncrementWords) :
    loadIncrementPrepend ports first (loadIncrementPrepend ports second words) = loadIncrementPrepend ports (first++second) words := by
  apply loadIncrementWordsEq
  intro port
  by_cases present : port ∈ ports <;> simp [loadIncrementPrependRead ports unique,present,List.append_assoc]

private theorem loadIncrementPrependWrite (ports : List LoadIncrementPort) (unique : ports.Nodup)
    (part : LoadIncrementPort) (apart : part ∉ ports) (prefixWord data : List LoadIncrementSymbol) (words : LoadIncrementWords) :
    loadIncrementPrepend ports prefixWord (loadIncrementPut words part data) =
      loadIncrementPut (loadIncrementPrepend ports prefixWord words) part data := by
  apply loadIncrementWordsEq
  intro port
  by_cases same : port = part
  · subst port
    simp [loadIncrementPrependRead ports unique,loadIncrementGetPut,apart]
  · simp [loadIncrementPrependRead ports unique,loadIncrementGetPut,same]

private theorem loadIncrementKeepStepAux (ports : List LoadIncrementPort) (symbol : LoadIncrementSymbol)
    (rest : LoadIncrementCode) (words : LoadIncrementWords) :
    TM2.stepAux (loadIncrementKeep ports rest)
        (some symbol,LoadIncrementMultiply.initialState,LoadIncrementUpdate.initialState)
        (loadIncrementTapes words) =
      TM2.stepAux rest
        (some symbol,LoadIncrementMultiply.initialState,LoadIncrementUpdate.initialState)
        (loadIncrementTapes (loadIncrementPrepend ports [symbol] words)) := by
  induction ports generalizing words with
  | nil => rfl
  | cons port ports ih =>
    change TM2.stepAux (loadIncrementKeep ports rest) _ (Function.update (loadIncrementTapes words) (loadIncrementSlot port)
        (symbol::loadIncrementTapes words (loadIncrementSlot port))) = _
    rw [loadIncrementRead,loadIncrementWrite]
    exact ih _

private theorem loadIncrementMoveUnique (part : LoadIncrementMove) : (loadIncrementMoveTo part).Nodup := by
  cases part <;> decide +revert

private theorem loadIncrementMoveApart (part : LoadIncrementMove) : loadIncrementMoveFrom part ∉ loadIncrementMoveTo part := by
  cases part <;> decide +revert

private theorem loadIncrementMoveOne (part : LoadIncrementMove) (symbol : LoadIncrementSymbol) (tail : List LoadIncrementSymbol)
    (words : LoadIncrementWords) :
    steinerUnaryLoadIncrementMachine.step
      (loadIncrementCfg (some (.move part)) (loadIncrementPut words (loadIncrementMoveFrom part) (symbol::tail))) =
      some (loadIncrementCfg (some (.move part))
        (loadIncrementPut (loadIncrementPrepend (loadIncrementMoveTo part) [symbol] words) (loadIncrementMoveFrom part) tail)) := by
  change some (TM2.stepAux (loadIncrementProgram (.move part)) loadIncrementInitial
    (loadIncrementTapes (loadIncrementPut words (loadIncrementMoveFrom part) (symbol::tail)))) = _
  simp only [loadIncrementProgram,loadIncrementPop,TM2.stepAux,loadIncrementRead,loadIncrementGetPut,ite_true,
    List.head?_cons,List.tail_cons,Option.isSome_some,Bool.cond_true,loadIncrementWrite,loadIncrementPutPut]
  rw [loadIncrementKeepStepAux,loadIncrementPrependWrite _ (loadIncrementMoveUnique part) _ (loadIncrementMoveApart part)]
  rfl

private theorem loadIncrementMoveLast (part : LoadIncrementMove) (words : LoadIncrementWords) :
    steinerUnaryLoadIncrementMachine.step
      (loadIncrementCfg (some (.move part)) (loadIncrementPut words (loadIncrementMoveFrom part) [])) =
      some (loadIncrementCfg (loadIncrementMoveNext part) (loadIncrementPut words (loadIncrementMoveFrom part) [])) := by
  change some (TM2.stepAux (loadIncrementProgram (.move part)) loadIncrementInitial
    (loadIncrementTapes (loadIncrementPut words (loadIncrementMoveFrom part) []))) = _
  simp only [loadIncrementProgram,loadIncrementPop,TM2.stepAux,loadIncrementRead,loadIncrementGetPut,ite_true,
    List.head?_nil,List.tail_nil,Option.isSome_none,Bool.cond_false,loadIncrementWrite,loadIncrementPutPut,loadIncrementMoveEnd]
  cases loadIncrementMoveNext part <;> rfl

private def loadIncrementMove (part : LoadIncrementMove) (word : List LoadIncrementSymbol) (words : LoadIncrementWords) :
    LoadIncrementRun (loadIncrementCfg (some (.move part)) (loadIncrementPut words (loadIncrementMoveFrom part) word))
      (loadIncrementCfg (loadIncrementMoveNext part) (loadIncrementPut
        (loadIncrementPrepend (loadIncrementMoveTo part) word.reverse words) (loadIncrementMoveFrom part) [])) (word.length+1) := by
  induction word generalizing words with
  | nil =>
    rw [List.reverse_nil,loadIncrementPrependEmpty _ (loadIncrementMoveUnique part)]
    exact loadIncrementOne (loadIncrementMoveLast part words)
  | cons symbol word ih =>
    have first := loadIncrementOne (loadIncrementMoveOne part symbol word words)
    have all := loadIncrementThen first (ih (loadIncrementPrepend (loadIncrementMoveTo part) [symbol] words))
    rw [loadIncrementPrependAppend _ (loadIncrementMoveUnique part)] at all
    simpa only [List.reverse_cons,List.length_cons,Nat.add_comm] using all

private theorem loadIncrementInit (word : List LoadIncrementSymbol) :
    initList steinerUnaryLoadIncrementMachine word = loadIncrementCfg (some .input) {live := word} := by
  apply congrArg (fun stk : Fin 9 → List LoadIncrementSymbol =>
    (⟨some .input,loadIncrementInitial,stk⟩ : steinerUnaryLoadIncrementMachine.Cfg))
  funext i
  simp [steinerUnaryLoadIncrementMachine,loadIncrementTapes]

private theorem loadIncrementHalt (word : List LoadIncrementSymbol) :
    haltList steinerUnaryLoadIncrementMachine word = loadIncrementCfg none {output := word} := by
  apply congrArg (fun stk : Fin 9 → List LoadIncrementSymbol =>
    (⟨none,loadIncrementInitial,stk⟩ : steinerUnaryLoadIncrementMachine.Cfg))
  funext i
  fin_cases i <;> rfl

private theorem loadIncrementInputBit (bit : Bool) (rest : List LoadIncrementSymbol) (words : LoadIncrementWords) :
    steinerUnaryLoadIncrementMachine.step (loadIncrementCfg (some .input) {words with live := some bit::rest}) =
      some (loadIncrementCfg (some .input) {words with live := rest,archive := some bit::words.archive}) := by
  change some (⟨some .input,loadIncrementInitial,Function.update (Function.update
    (loadIncrementTapes {words with live := some bit::rest}) (loadIncrementSlot .live) rest)
    (loadIncrementSlot .archive) (some bit::words.archive)⟩ : steinerUnaryLoadIncrementMachine.Cfg) = _
  rw [loadIncrementWrite,loadIncrementWrite]
  rfl

private theorem loadIncrementInputEnd (rest : List LoadIncrementSymbol) (words : LoadIncrementWords) :
    steinerUnaryLoadIncrementMachine.step (loadIncrementCfg (some .input) {words with live := none::rest}) =
      some (loadIncrementCfg (some (.move .archiveLookup)) {words with live := rest}) := by
  change some (⟨some (.move .archiveLookup),loadIncrementInitial,Function.update
    (loadIncrementTapes {words with live := none::rest}) (loadIncrementSlot .live) rest⟩ : steinerUnaryLoadIncrementMachine.Cfg) = _
  rw [loadIncrementWrite]
  rfl

private def loadIncrementInput (bits : List Bool) (rest : List LoadIncrementSymbol) (words : LoadIncrementWords) :
    LoadIncrementRun (loadIncrementCfg (some .input) {words with live := bits.map some++none::rest})
      (loadIncrementCfg (some (.move .archiveLookup))
        {words with live := rest,archive := (bits.map some).reverse++words.archive}) (bits.length+1) := by
  induction bits generalizing words with
  | nil => exact loadIncrementOne (loadIncrementInputEnd rest words)
  | cons bit bits ih =>
    have first := loadIncrementOne (loadIncrementInputBit bit (bits.map some++none::rest) words)
    have tail := ih {words with archive := some bit::words.archive}
    simpa only [List.map_cons,List.cons_append,List.reverse_cons,List.append_assoc,List.singleton_append,List.nil_append,
      List.length_cons,Nat.add_comm] using loadIncrementThen first tail

private def loadIncrementPrepare (bits : List Bool) (lookup : List LoadIncrementSymbol) :
    LoadIncrementRun (initList steinerUnaryLoadIncrementMachine (bits.map some++none::lookup))
      (loadIncrementCfg (some loadIncrementMultiplyStart) {live := bits.map some,lookup := lookup.reverse})
      (2*bits.length+lookup.length+3) := by
  let P := bits.map some
  have read := loadIncrementInput bits lookup {}
  have save := loadIncrementMove .archiveLookup lookup {archive := P.reverse}
  have feed := loadIncrementMove .feedFactors P.reverse {lookup := lookup.reverse}
  simp only [List.append_nil] at read
  simp only [loadIncrementMoveFrom,loadIncrementMoveTo,loadIncrementMoveNext,loadIncrementPut,loadIncrementGet,loadIncrementPrepend,
    List.foldl_cons,List.foldl_nil,List.append_nil,List.reverse_reverse,List.length_reverse] at save feed
  rw [loadIncrementInit]
  apply loadIncrementWithin (loadIncrementThen (loadIncrementThen read save) feed)
  change bits.length+1+(lookup.length+1)+(P.length+1) ≤ _
  simp only [P,List.length_map]
  omega

private def loadIncrementFeed (product lookup : List LoadIncrementSymbol) :
    LoadIncrementRun (loadIncrementCfg (some (.move .archiveProduct)) {product := product,lookup := lookup.reverse})
      (loadIncrementCfg (some loadIncrementUpdateStart) {live := product++lookup}) (2*product.length+lookup.length+3) := by
  have archive := loadIncrementMove .archiveProduct product {lookup := lookup.reverse}
  have lookupStep := loadIncrementMove .feedLookup lookup.reverse {archive := product.reverse}
  have productStep := loadIncrementMove .feedProduct product.reverse {live := lookup}
  simp only [loadIncrementMoveFrom,loadIncrementMoveTo,loadIncrementMoveNext,loadIncrementPut,loadIncrementGet,loadIncrementPrepend,
    List.foldl_cons,List.foldl_nil,List.append_nil,List.reverse_reverse,List.length_reverse] at archive lookupStep productStep
  apply loadIncrementWithin (loadIncrementThen (loadIncrementThen archive lookupStep) productStep)
  omega

private theorem loadIncrementExtraBelow (lookup : List LoadIncrementSymbol) (i : Fin 9) (below : i.val < 7) :
    loadIncrementTapes {lookup := lookup} i = [] := by
  have apart (j : Fin 9) (above : 7 ≤ j.val) : i ≠ j := by
    intro same; subst j; omega
  simp only [loadIncrementTapes,apart 7 (by decide),apart 8 (by decide),ite_false,ite_self]

private noncomputable def loadIncrementMounted {k : ℕ} {A L R : Type} (slot : Fin k ↪ Fin 9)
    (tag : StackMachineTag A LoadIncrementSymbol L LoadIncrementLabel R LoadIncrementRegister)
    (returnTo : LoadIncrementLabel) (lookup : List LoadIncrementSymbol) (c : Turing.TM2.Cfg (fun _ : Fin k => A) L R) :
    steinerUnaryLoadIncrementMachine.Cfg :=
  StackIndexEmbedding.configuration slot (loadIncrementTapes {lookup := lookup}) (tag.returningConfiguration returnTo c)

private noncomputable def loadIncrementMountRun {k : ℕ} {A L R : Type} (slot : Fin k ↪ Fin 9)
    (tag : StackMachineTag A LoadIncrementSymbol L LoadIncrementLabel R LoadIncrementRegister)
    (returnTo : LoadIncrementLabel) (lookup : List LoadIncrementSymbol)
    (base : L → StackMachineTag.Program (Fin k) A L R)
    (code : LoadIncrementLabel → StackMachineTag.Program (Fin k) LoadIncrementSymbol LoadIncrementLabel LoadIncrementRegister)
    (tagged : ∀ l, code (tag.writeLabel l) = tag.returningStatement returnTo (base l))
    (mounted : ∀ l, loadIncrementProgram (tag.writeLabel l) = StackIndexEmbedding.statement slot (code (tag.writeLabel l)))
    {a b : Turing.TM2.Cfg (fun _ : Fin k => A) L R} {time : ℕ}
    (run : EvalsToInTime (TM2.step base) a (some b) time) :
    LoadIncrementRun (loadIncrementMounted slot tag returnTo lookup a) (loadIncrementMounted slot tag returnTo lookup b) time := by
  have move {c d : Turing.TM2.Cfg (fun _ : Fin k => A) L R} (step : TM2.step base c = some d) :
      steinerUnaryLoadIncrementMachine.step (loadIncrementMounted slot tag returnTo lookup c) =
        some (loadIncrementMounted slot tag returnTo lookup d) := by
    have ret := tag.step_embedded_return returnTo tagged step
    have lift := StackIndexEmbedding.step_on slot (base := code) (loadIncrementTapes {lookup := lookup})
      (tag.returningConfiguration returnTo c)
    rw [ret] at lift
    rcases c with ⟨label,r,stk⟩
    cases label with
    | none => contradiction
    | some l =>
      change some (TM2.stepAux (StackIndexEmbedding.statement slot (code (tag.writeLabel l))) _ _) = _ at lift
      rw [← mounted l] at lift
      exact lift
  have trace := iterate_map_some (loadIncrementMounted slot tag returnTo lookup) move run.steps run.evals_in_steps
  exact ⟨⟨run.steps,trace⟩,run.steps_le_m⟩

private theorem loadIncrementMountedTapes {k : ℕ} (slot : Fin k ↪ Fin 9) (below : ∀ i, (slot i).val < 7)
    (port : Fin k) (word lookup : List LoadIncrementSymbol) (active : Fin k → List LoadIncrementSymbol)
    (shape : ∀ i, active i = if i = port then word else []) :
    StackIndexEmbedding.tapesAt slot active (loadIncrementTapes {lookup := lookup}) =
      Function.update (loadIncrementTapes {lookup := lookup}) (slot port) word := by
  funext i
  by_cases used : ∃ j, slot j = i
  · obtain ⟨j,rfl⟩ := used
    rw [StackIndexEmbedding.tapesAt_image,shape]
    by_cases equal : j = port
    · subst j; simp
    · rw [Function.update_of_ne (slot.injective.ne equal),ite_eq_right equal,loadIncrementExtraBelow _ _ (below j)]
  · have outside : ∀ j, slot j ≠ i := fun j eq => used ⟨j,eq⟩
    rw [StackIndexEmbedding.tapesAt_extra _ _ _ outside,Function.update_of_ne (outside port).symm]

private theorem loadIncrementBoundary {k : ℕ} {A L R : Type} (slot : Fin k ↪ Fin 9) (below : ∀ i, (slot i).val < 7)
    (tag : StackMachineTag A LoadIncrementSymbol L LoadIncrementLabel R LoadIncrementRegister) (returnTo label : LoadIncrementLabel)
    (lookup : List LoadIncrementSymbol) (words : LoadIncrementWords) (port : Fin k) (word : List LoadIncrementSymbol)
    (c : Turing.TM2.Cfg (fun _ : Fin k => A) L R)
    (labelEq : (tag.returningConfiguration returnTo c).l = some label) (registerEq : tag.writeRegister c.var = loadIncrementInitial)
    (tapesEq : ∀ i, (c.stk i).map tag.writeSymbol = if i = port then word else [])
    (wordAt : Function.update (loadIncrementTapes {lookup := lookup}) (slot port) word = loadIncrementTapes words) :
    loadIncrementMounted slot tag returnTo lookup c = loadIncrementCfg (some label) words := by
  change (⟨(tag.returningConfiguration returnTo c).l,tag.writeRegister c.var,
    StackIndexEmbedding.tapesAt slot (fun i => (c.stk i).map tag.writeSymbol) (loadIncrementTapes {lookup := lookup})⟩ :
    steinerUnaryLoadIncrementMachine.Cfg) = _
  rw [labelEq,registerEq,loadIncrementMountedTapes slot below port word lookup _ tapesEq,wordAt]
  rfl

private noncomputable def loadIncrementMultiplyRun (lookup : List LoadIncrementSymbol)
    {input output : List Bool} {time : ℕ} (run : TM2OutputsInTime LoadIncrementMultiply input (some output) time) :
    LoadIncrementRun (loadIncrementCfg (some loadIncrementMultiplyStart) {live := input.map some,lookup := lookup})
      (loadIncrementCfg (some (.move .archiveProduct)) {product := output.map some,lookup := lookup}) time := by
  let returnTo : LoadIncrementLabel := .move .archiveProduct
  have below (i : Fin 7) : (loadIncrementMultiplySlots i).val < 7 := i.isLt
  have first := loadIncrementBoundary loadIncrementMultiplySlots below loadIncrementMultiplyTag returnTo loadIncrementMultiplyStart
    lookup {live := input.map some,lookup := lookup} 0 (input.map some) (initList LoadIncrementMultiply input) rfl rfl (by
      intro i
      change (if i = 0 then input else []).map some = _
      split <;> rfl) (loadIncrementWrite {lookup := lookup} .live (input.map some))
  have last := loadIncrementBoundary loadIncrementMultiplySlots below loadIncrementMultiplyTag returnTo returnTo
    lookup {product := output.map some,lookup := lookup} 4 (output.map some) (haltList LoadIncrementMultiply output) rfl rfl (by
      intro i
      change (if i = 4 then output else []).map some = _
      split <;> rfl) (loadIncrementWrite {lookup := lookup} .product (output.map some))
  have lifted := loadIncrementMountRun loadIncrementMultiplySlots loadIncrementMultiplyTag returnTo lookup LoadIncrementMultiply.m
    loadIncrementMultiplyCode (fun _ => rfl) (fun _ => rfl) run
  rw [first,last] at lifted
  exact lifted

private noncomputable def loadIncrementUpdateRun {input output : List LoadIncrementSymbol} {time : ℕ}
    (run : TM2OutputsInTime LoadIncrementUpdate input (some output) time) :
    LoadIncrementRun (loadIncrementCfg (some loadIncrementUpdateStart) {live := input})
      (haltList steinerUnaryLoadIncrementMachine output) (time+1) := by
  have below (i : Fin 4) : (loadIncrementUpdateSlots i).val < 7 := i.isLt.trans_le (by decide)
  have first := loadIncrementBoundary loadIncrementUpdateSlots below loadIncrementUpdateTag .finish loadIncrementUpdateStart
    [] {live := input} 0 input (initList LoadIncrementUpdate input) rfl rfl (by
      intro i
      change ((initList LoadIncrementUpdate input).stk i).map id = _
      rw [List.map_id]
      rfl) (loadIncrementWrite {} .live input)
  have last := loadIncrementBoundary loadIncrementUpdateSlots below loadIncrementUpdateTag .finish .finish
    [] {output := output} 3 output (haltList LoadIncrementUpdate output) rfl rfl (by
      intro i
      change ((haltList LoadIncrementUpdate output).stk i).map id = _
      rw [List.map_id]
      rfl) (loadIncrementWrite {} .output output)
  have lifted := loadIncrementMountRun loadIncrementUpdateSlots loadIncrementUpdateTag .finish [] LoadIncrementUpdate.m
    loadIncrementUpdateCode (fun _ => rfl) (fun _ => rfl) run
  rw [first,last] at lifted
  rw [loadIncrementHalt]
  exact loadIncrementThen lifted (loadIncrementOne rfl)

private theorem loadIncrementFactorSize (base row : ℕ) : (encodeSteinerUnaryFactorProduct [base,row]).length = base+row+2 := by
  change ((List.replicate base true++[false])++((List.replicate row true++[false])++[])).length = _
  simp only [List.length_append,List.length_replicate,List.length_singleton,List.length_nil,Nat.add_zero]
  omega

private theorem loadIncrementProduct (base row : ℕ) :
    (steinerUnaryFactorProductAnswer [base,row]).map some = List.replicate (base*row) (some true) := by
  change (List.replicate ([base,row] : List ℕ).prod true).map some = _
  simp only [List.prod_cons,List.prod_nil,mul_one,List.map_replicate]

private theorem loadIncrementQuery (cells : List (List Bool)) (base row column : ℕ) :
    encodeSteinerUnaryBitWordLookup cells (column+base*row) =
      (steinerUnaryFactorProductAnswer [base,row]).map some++encodeSteinerUnaryBitWordLookup cells column := by
  rw [loadIncrementProduct,encodeSteinerUnaryBitWordLookup,encodeSteinerUnaryBitWordLookup,Nat.add_comm column (base*row),
    List.replicate_add,List.append_assoc]

private theorem loadIncrementEvalMono (p : Polynomial ℕ) : Monotone p.eval := by
  intro x y bound
  change p.eval x ≤ p.eval y
  rw [Polynomial.eval_eq_sum_range,Polynomial.eval_eq_sum_range]
  exact Finset.sum_le_sum (fun _ _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left bound _))

/-- A product of two supplied unary factors has quadratic length in the original frame. -/
noncomputable def steinerUnaryLoadIncrementTime (size : ℕ) : ℕ :=
  (steinerUnaryFactorProductMachine_polytime 2).time.eval size+5*(size*size)+6*size+7

/-- The native multiplier and fixed-width update use the original row-major address. -/
noncomputable def steinerUnaryLoadIncrementMachine_run (cells : List (List Bool)) (base row column : ℕ) :
    let input := encodeSteinerUnaryLoadIncrement cells base row column
    TM2OutputsInTime steinerUnaryLoadIncrementMachine input (some (steinerUnaryLoadIncrementAnswer cells base row column))
      (steinerUnaryLoadIncrementTime input.length) := by
  let P := encodeSteinerUnaryFactorProduct [base,row]
  let L := encodeSteinerUnaryBitWordLookup cells column
  let M := steinerUnaryFactorProductAnswer [base,row]
  let Q := M.map some
  let I := encodeSteinerUnaryLoadIncrement cells base row column
  let J := encodeSteinerUnaryBitWordLookup cells (column+base*row)
  let X := I.length
  let p := (steinerUnaryFactorProductMachine_polytime 2).time
  have shape : J = Q++L := loadIncrementQuery cells base row column
  have size : X = P.length+L.length+1 := by
    change (P.map some++none::L).length = _
    simp only [List.length_append,List.length_cons,List.length_map]
    omega
  have factorSize := loadIncrementFactorSize base row
  change P.length = base+row+2 at factorSize
  have factorsFit : P.length ≤ X := by omega
  have baseFits : base ≤ X := by omega
  have rowFits : row ≤ X := by omega
  have productSize : Q.length = base*row := by
    change ((steinerUnaryFactorProductAnswer [base,row]).map some).length = _
    rw [loadIncrementProduct,List.length_replicate]
  have productFits : Q.length ≤ X*X := productSize ▸ Nat.mul_le_mul baseFits rowFits
  have querySize : J.length = Q.length+L.length := by rw [shape,List.length_append]
  have transitionLimit := loadIncrementEvalMono p factorsFit
  change p.eval P.length ≤ p.eval X at transitionLimit
  have start := loadIncrementPrepare P L
  have multiply := steinerUnaryFactorProductMachine_run [base,row]
  change TM2OutputsInTime LoadIncrementMultiply P (some M) (steinerUnaryFactorProductTime 2 P.length) at multiply
  rw [← steinerUnaryFactorProductTime_eval 2 P.length] at multiply
  have evaluated := loadIncrementMultiplyRun L.reverse multiply
  have prepare := loadIncrementFeed Q L
  rw [← shape] at prepare
  have update := loadIncrementUpdateRun (steinerUnaryBitWordIncrementMachine_run cells (column+base*row))
  have all := loadIncrementThen (loadIncrementThen (loadIncrementThen start evaluated) prepare) update
  change TM2OutputsInTime steinerUnaryLoadIncrementMachine I (some (steinerUnaryLoadIncrementAnswer cells base row column))
    (steinerUnaryLoadIncrementTime X)
  apply loadIncrementWithin all
  change 2*P.length+L.length+3+p.eval P.length+(2*Q.length+L.length+3)+(3*J.length+1+1) ≤
    p.eval X+5*(X*X)+6*X+7
  omega

/-- Address preparation and table replacement have a uniform transition polynomial. -/
noncomputable def steinerUnaryLoadIncrementMachine_polytime :
    TM2ComputableInPolyTime
      (fun input : List (List Bool) × ℕ × ℕ × ℕ => encodeSteinerUnaryLoadIncrement input.1 input.2.1 input.2.2.1 input.2.2.2)
      id (fun input => steinerUnaryLoadIncrementAnswer input.1 input.2.1 input.2.2.1 input.2.2.2) where
  tm := steinerUnaryLoadIncrementMachine
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time := (steinerUnaryFactorProductMachine_polytime 2).time+Polynomial.C 5*(Polynomial.X*Polynomial.X)+
    Polynomial.C 6*Polynomial.X+Polynomial.C 7
  outputsFun input := by
    simpa only [Equiv.refl,List.map_id_fun,id_eq,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X,
      steinerUnaryLoadIncrementTime] using steinerUnaryLoadIncrementMachine_run input.1 input.2.1 input.2.2.1 input.2.2.2

end OnlineReachabilityPreservers
