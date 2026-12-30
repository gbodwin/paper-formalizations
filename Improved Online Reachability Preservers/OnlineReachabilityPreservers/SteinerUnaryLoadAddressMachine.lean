import OnlineReachabilityPreservers.SteinerUnaryBitWordLookupMachine
import OnlineReachabilityPreservers.SteinerUnaryFactorProductMachine

/-! Compute the row-major address and read the exact supplied binary load word. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

/-- The two factors precede the column and its delimited table. -/
def encodeSteinerUnaryLoadAddress (cells : List (List Bool)) (base row column : ℕ) : List (Option Bool) :=
  (encodeSteinerUnaryFactorProduct [base,row]).map some++none::encodeSteinerUnaryBitWordLookup cells column

/-- The exact read at the row-major address, including a missing address. -/
def steinerUnaryLoadAddressAnswer (cells : List (List Bool)) (base row column : ℕ) : List (Option Bool) :=
  steinerUnaryBitWordLookupAnswer cells (column+base*row)

/-- This is the exact output of the original binary-address read for corresponding keys. -/
theorem steinerUnaryLoadAddressAnswer_binary (cells : List (List Bool)) (base row column : List Bool) :
    steinerUnaryLoadAddressAnswer cells (binaryWordValue base) (binaryWordValue row) (binaryWordValue column) =
      encodeSteinerUnaryBitWordLookupOutput (thinLoadAccessWithBinaryWork cells base row column none).1.1 :=
  steinerUnaryBitWordLookupAnswer_binaryAddress cells base row column

private abbrev LoadAddressSymbol := Option Bool
private abbrev LoadAddressMultiply := steinerUnaryFactorProductMachine
private abbrev LoadAddressRead := steinerUnaryBitWordLookupMachine
private instance : Fintype LoadAddressMultiply.Λ := LoadAddressMultiply.ΛFin
private instance : Fintype LoadAddressMultiply.σ := LoadAddressMultiply.σFin
private instance : Fintype LoadAddressRead.Λ := LoadAddressRead.ΛFin
private instance : Fintype LoadAddressRead.σ := LoadAddressRead.σFin

private inductive LoadAddressMove where
  | archiveLookup | feedFactors | archiveProduct | feedLookup | feedProduct
  deriving DecidableEq

private instance : Fintype LoadAddressMove where
  elems := {.archiveLookup,.feedFactors,.archiveProduct,.feedLookup,.feedProduct}
  complete := by intro part; cases part <;> simp

private inductive LoadAddressLabel where
  | input | move (part : LoadAddressMove) | finish
  | multiply (label : LoadAddressMultiply.Λ) | read (label : LoadAddressRead.Λ)
  deriving Fintype

private inductive LoadAddressPort where
  | live | product | archive | lookup
  deriving DecidableEq

private def loadAddressSlot : LoadAddressPort → Fin 9
  | .live => 0
  | .product => 4
  | .archive => 7
  | .lookup => 8

private abbrev LoadAddressRegister := Option LoadAddressSymbol × LoadAddressMultiply.σ × LoadAddressRead.σ
private abbrev LoadAddressCode := StackMachineTag.Program (Fin 9) LoadAddressSymbol LoadAddressLabel LoadAddressRegister

private def loadAddressInitial : LoadAddressRegister := (none,LoadAddressMultiply.initialState,LoadAddressRead.initialState)
private def loadAddressNext (label : LoadAddressLabel) : LoadAddressCode := load (fun _ => loadAddressInitial) (goto fun _ => label)
private def loadAddressStop : LoadAddressCode := load (fun _ => loadAddressInitial) halt
private def loadAddressPop (port : LoadAddressPort) (rest : LoadAddressCode) : LoadAddressCode :=
  pop (loadAddressSlot port) (fun _ word => (word,LoadAddressMultiply.initialState,LoadAddressRead.initialState)) rest

private def loadAddressKeep (ports : List LoadAddressPort) (rest : LoadAddressCode) : LoadAddressCode :=
  ports.foldr (fun port code => push (loadAddressSlot port) (fun r => r.1.getD none) code) rest

private def loadAddressMultiplyStart : LoadAddressLabel := .multiply LoadAddressMultiply.main
private def loadAddressReadStart : LoadAddressLabel := .read LoadAddressRead.main

private def loadAddressMoveFrom : LoadAddressMove → LoadAddressPort
  | .archiveLookup => .live
  | .archiveProduct => .product
  | .feedFactors | .feedProduct => .archive
  | .feedLookup => .lookup

private def loadAddressMoveTo : LoadAddressMove → List LoadAddressPort
  | .archiveLookup => [.lookup]
  | .archiveProduct => [.archive]
  | .feedFactors | .feedLookup | .feedProduct => [.live]

private def loadAddressMoveNext : LoadAddressMove → Option LoadAddressLabel
  | .archiveLookup => some (.move .feedFactors)
  | .feedFactors => some loadAddressMultiplyStart
  | .archiveProduct => some (.move .feedLookup)
  | .feedLookup => some (.move .feedProduct)
  | .feedProduct => some loadAddressReadStart

private def loadAddressMoveEnd (part : LoadAddressMove) : LoadAddressCode :=
  (loadAddressMoveNext part).elim loadAddressStop loadAddressNext

private def loadAddressMultiplyTag :
    StackMachineTag Bool LoadAddressSymbol LoadAddressMultiply.Λ LoadAddressLabel
      LoadAddressMultiply.σ LoadAddressRegister where
  writeSymbol := some
  readSymbol := id
  writeRegister r := (none,r,LoadAddressRead.initialState)
  readRegister r := r.2.1
  writeLabel := .multiply
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def loadAddressReadTag :
    StackMachineTag LoadAddressSymbol LoadAddressSymbol LoadAddressRead.Λ LoadAddressLabel
      LoadAddressRead.σ LoadAddressRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister r := (none,LoadAddressMultiply.initialState,r)
  readRegister r := r.2.2
  writeLabel := .read
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def loadAddressSlots {k : ℕ} (upper : k ≤ 9) : Fin k ↪ Fin 9 where
  toFun i := ⟨i.val,i.isLt.trans_le upper⟩
  inj' := fun _ _ same => Fin.ext (congrArg (Fin.val : Fin 9 → ℕ) same)

private def loadAddressMultiplySlots : Fin 7 ↪ Fin 9 := loadAddressSlots (by decide)
private def loadAddressReadSlots : Fin 3 ↪ Fin 9 := loadAddressSlots (by decide)

private def loadAddressMultiplyCode : LoadAddressLabel →
    StackMachineTag.Program (Fin 7) LoadAddressSymbol LoadAddressLabel LoadAddressRegister
  | .multiply label => loadAddressMultiplyTag.returningStatement (.move .archiveProduct) (LoadAddressMultiply.m label)
  | _ => halt

private def loadAddressReadCode : LoadAddressLabel →
    StackMachineTag.Program (Fin 3) LoadAddressSymbol LoadAddressLabel LoadAddressRegister
  | .read label => loadAddressReadTag.returningStatement .finish (LoadAddressRead.m label)
  | _ => halt

private def loadAddressProgram : LoadAddressLabel → LoadAddressCode
  | .input => loadAddressPop .live <|
      branch (fun r => decide (r.1 = some none)) (loadAddressNext (.move .archiveLookup))
        (loadAddressKeep [.archive] (loadAddressNext .input))
  | .move part => loadAddressPop (loadAddressMoveFrom part) <|
      branch (fun r => r.1.isSome) (loadAddressKeep (loadAddressMoveTo part) (loadAddressNext (.move part))) (loadAddressMoveEnd part)
  | .multiply label => StackIndexEmbedding.statement loadAddressMultiplySlots (loadAddressMultiplyCode (.multiply label))
  | .read label => StackIndexEmbedding.statement loadAddressReadSlots (loadAddressReadCode (.read label))
  | .finish => loadAddressStop

/-- Multiply the two unary factors and prepend their product to the supplied column address. -/
abbrev steinerUnaryLoadAddressMachine : FinTM2 where
  K := Fin 9
  k₀ := 0
  k₁ := 0
  Γ _ := LoadAddressSymbol
  Λ := LoadAddressLabel
  main := .input
  σ := LoadAddressRegister
  initialState := loadAddressInitial
  m := loadAddressProgram

@[ext]
private structure LoadAddressWords where
  live : List LoadAddressSymbol := []
  product : List LoadAddressSymbol := []
  archive : List LoadAddressSymbol := []
  lookup : List LoadAddressSymbol := []

private def loadAddressGet (words : LoadAddressWords) : LoadAddressPort → List LoadAddressSymbol
  | .live => words.live
  | .product => words.product
  | .archive => words.archive
  | .lookup => words.lookup

private def loadAddressPut (words : LoadAddressWords) (port : LoadAddressPort) (word : List LoadAddressSymbol) : LoadAddressWords :=
  match port with
  | .live => {words with live := word}
  | .product => {words with product := word}
  | .archive => {words with archive := word}
  | .lookup => {words with lookup := word}

private def loadAddressTapes (words : LoadAddressWords) (i : Fin 9) : List LoadAddressSymbol :=
  if i = 0 then words.live else if i = 4 then words.product else if i = 7 then words.archive
  else if i = 8 then words.lookup else []

private def loadAddressCfg (label : Option LoadAddressLabel) (words : LoadAddressWords) : steinerUnaryLoadAddressMachine.Cfg :=
  ⟨label,loadAddressInitial,loadAddressTapes words⟩

private abbrev LoadAddressRun (a b : steinerUnaryLoadAddressMachine.Cfg) (time : ℕ) :=
  EvalsToInTime steinerUnaryLoadAddressMachine.step a (some b) time

private def loadAddressOne {a b : steinerUnaryLoadAddressMachine.Cfg}
    (step : steinerUnaryLoadAddressMachine.step a = some b) : LoadAddressRun a b 1 :=
  ⟨⟨1,step⟩,le_rfl⟩

private def loadAddressThen {a b c : steinerUnaryLoadAddressMachine.Cfg} {x y : ℕ}
    (first : LoadAddressRun a b x) (second : LoadAddressRun b c y) : LoadAddressRun a c (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ first second

private def loadAddressWithin {a b : steinerUnaryLoadAddressMachine.Cfg} {x y : ℕ}
    (run : LoadAddressRun a b x) (fits : x ≤ y) : LoadAddressRun a b y := ⟨run.toEvalsTo,run.steps_le_m.trans fits⟩

private theorem loadAddressRead (words : LoadAddressWords) (port : LoadAddressPort) :
    loadAddressTapes words (loadAddressSlot port) = loadAddressGet words port := by
  cases port <;> rfl

private theorem loadAddressWrite (words : LoadAddressWords) (port : LoadAddressPort) (data : List LoadAddressSymbol) :
    Function.update (loadAddressTapes words) (loadAddressSlot port) data =
      loadAddressTapes (loadAddressPut words port data) := by
  cases port <;> funext i <;> fin_cases i <;> rfl

private theorem loadAddressGetPut (words : LoadAddressWords) (port read : LoadAddressPort) (data : List LoadAddressSymbol) :
    loadAddressGet (loadAddressPut words port data) read = if read = port then data else loadAddressGet words read := by
  cases port <;> cases read <;> rfl

private theorem loadAddressPutPut (words : LoadAddressWords) (port : LoadAddressPort)
    (first second : List LoadAddressSymbol) :
    loadAddressPut (loadAddressPut words port first) port second = loadAddressPut words port second := by
  cases port <;> rfl

private theorem loadAddressWordsEq {a b : LoadAddressWords} (equal : ∀ port, loadAddressGet a port = loadAddressGet b port) :
    a = b :=
  LoadAddressWords.ext (equal .live) (equal .product) (equal .archive) (equal .lookup)

private def loadAddressPrepend (ports : List LoadAddressPort) (data : List LoadAddressSymbol)
    (words : LoadAddressWords) : LoadAddressWords :=
  ports.foldl (fun ws port => loadAddressPut ws port (data++loadAddressGet ws port)) words

private theorem loadAddressPrependRead (ports : List LoadAddressPort) (unique : ports.Nodup)
    (data : List LoadAddressSymbol) (words : LoadAddressWords) (port : LoadAddressPort) :
    loadAddressGet (loadAddressPrepend ports data words) port =
      if port ∈ ports then data++loadAddressGet words port else loadAddressGet words port := by
  induction ports generalizing words with
  | nil => simp [loadAddressPrepend]
  | cons first rest ih =>
    let next := loadAddressPut words first (data++loadAddressGet words first)
    have separate := List.nodup_cons.mp unique
    change loadAddressGet (loadAddressPrepend rest data next) port =
      if port ∈ first::rest then data++loadAddressGet words port else loadAddressGet words port
    rw [ih separate.2,loadAddressGetPut]
    by_cases same : port = first
    · subst port; simp [separate.1]
    · simp [same,List.mem_cons]

private theorem loadAddressPrependEmpty (ports : List LoadAddressPort) (unique : ports.Nodup) (words : LoadAddressWords) :
    loadAddressPrepend ports [] words = words := by
  apply loadAddressWordsEq
  intro port
  simp only [loadAddressPrependRead ports unique,List.nil_append,ite_self]

private theorem loadAddressPrependAppend (ports : List LoadAddressPort) (unique : ports.Nodup)
    (first second : List LoadAddressSymbol) (words : LoadAddressWords) :
    loadAddressPrepend ports first (loadAddressPrepend ports second words) = loadAddressPrepend ports (first++second) words := by
  apply loadAddressWordsEq
  intro port
  by_cases present : port ∈ ports <;> simp [loadAddressPrependRead ports unique,present,List.append_assoc]

private theorem loadAddressPrependWrite (ports : List LoadAddressPort) (unique : ports.Nodup)
    (part : LoadAddressPort) (apart : part ∉ ports) (prefixWord data : List LoadAddressSymbol) (words : LoadAddressWords) :
    loadAddressPrepend ports prefixWord (loadAddressPut words part data) =
      loadAddressPut (loadAddressPrepend ports prefixWord words) part data := by
  apply loadAddressWordsEq
  intro port
  by_cases same : port = part
  · subst port
    simp [loadAddressPrependRead ports unique,loadAddressGetPut,apart]
  · simp [loadAddressPrependRead ports unique,loadAddressGetPut,same]

private theorem loadAddressKeepStepAux (ports : List LoadAddressPort) (symbol : LoadAddressSymbol)
    (rest : LoadAddressCode) (words : LoadAddressWords) :
    TM2.stepAux (loadAddressKeep ports rest)
        (some symbol,LoadAddressMultiply.initialState,LoadAddressRead.initialState)
        (loadAddressTapes words) =
      TM2.stepAux rest
        (some symbol,LoadAddressMultiply.initialState,LoadAddressRead.initialState)
        (loadAddressTapes (loadAddressPrepend ports [symbol] words)) := by
  induction ports generalizing words with
  | nil => rfl
  | cons port ports ih =>
    change TM2.stepAux (loadAddressKeep ports rest) _ (Function.update (loadAddressTapes words) (loadAddressSlot port)
        (symbol::loadAddressTapes words (loadAddressSlot port))) = _
    rw [loadAddressRead,loadAddressWrite]
    exact ih _

private theorem loadAddressMoveUnique (part : LoadAddressMove) : (loadAddressMoveTo part).Nodup := by
  cases part <;> decide +revert

private theorem loadAddressMoveApart (part : LoadAddressMove) : loadAddressMoveFrom part ∉ loadAddressMoveTo part := by
  cases part <;> decide +revert

private theorem loadAddressMoveOne (part : LoadAddressMove) (symbol : LoadAddressSymbol) (tail : List LoadAddressSymbol)
    (words : LoadAddressWords) :
    steinerUnaryLoadAddressMachine.step
      (loadAddressCfg (some (.move part)) (loadAddressPut words (loadAddressMoveFrom part) (symbol::tail))) =
      some (loadAddressCfg (some (.move part))
        (loadAddressPut (loadAddressPrepend (loadAddressMoveTo part) [symbol] words) (loadAddressMoveFrom part) tail)) := by
  change some (TM2.stepAux (loadAddressProgram (.move part)) loadAddressInitial
    (loadAddressTapes (loadAddressPut words (loadAddressMoveFrom part) (symbol::tail)))) = _
  simp only [loadAddressProgram,loadAddressPop,TM2.stepAux,loadAddressRead,loadAddressGetPut,ite_true,
    List.head?_cons,List.tail_cons,Option.isSome_some,Bool.cond_true,loadAddressWrite,loadAddressPutPut]
  rw [loadAddressKeepStepAux,loadAddressPrependWrite _ (loadAddressMoveUnique part) _ (loadAddressMoveApart part)]
  rfl

private theorem loadAddressMoveLast (part : LoadAddressMove) (words : LoadAddressWords) :
    steinerUnaryLoadAddressMachine.step
      (loadAddressCfg (some (.move part)) (loadAddressPut words (loadAddressMoveFrom part) [])) =
      some (loadAddressCfg (loadAddressMoveNext part) (loadAddressPut words (loadAddressMoveFrom part) [])) := by
  change some (TM2.stepAux (loadAddressProgram (.move part)) loadAddressInitial
    (loadAddressTapes (loadAddressPut words (loadAddressMoveFrom part) []))) = _
  simp only [loadAddressProgram,loadAddressPop,TM2.stepAux,loadAddressRead,loadAddressGetPut,ite_true,
    List.head?_nil,List.tail_nil,Option.isSome_none,Bool.cond_false,loadAddressWrite,loadAddressPutPut,loadAddressMoveEnd]
  cases loadAddressMoveNext part <;> rfl

private def loadAddressMove (part : LoadAddressMove) (word : List LoadAddressSymbol) (words : LoadAddressWords) :
    LoadAddressRun (loadAddressCfg (some (.move part)) (loadAddressPut words (loadAddressMoveFrom part) word))
      (loadAddressCfg (loadAddressMoveNext part) (loadAddressPut
        (loadAddressPrepend (loadAddressMoveTo part) word.reverse words) (loadAddressMoveFrom part) [])) (word.length+1) := by
  induction word generalizing words with
  | nil =>
    rw [List.reverse_nil,loadAddressPrependEmpty _ (loadAddressMoveUnique part)]
    exact loadAddressOne (loadAddressMoveLast part words)
  | cons symbol word ih =>
    have first := loadAddressOne (loadAddressMoveOne part symbol word words)
    have all := loadAddressThen first (ih (loadAddressPrepend (loadAddressMoveTo part) [symbol] words))
    rw [loadAddressPrependAppend _ (loadAddressMoveUnique part)] at all
    simpa only [List.reverse_cons,List.length_cons,Nat.add_comm] using all

private theorem loadAddressInit (word : List LoadAddressSymbol) :
    initList steinerUnaryLoadAddressMachine word = loadAddressCfg (some .input) {live := word} := by
  apply congrArg (fun stk : Fin 9 → List LoadAddressSymbol =>
    (⟨some .input,loadAddressInitial,stk⟩ : steinerUnaryLoadAddressMachine.Cfg))
  funext i
  simp [steinerUnaryLoadAddressMachine,loadAddressTapes]

private theorem loadAddressHalt (word : List LoadAddressSymbol) :
    haltList steinerUnaryLoadAddressMachine word = loadAddressCfg none {live := word} := by
  apply congrArg (fun stk : Fin 9 → List LoadAddressSymbol =>
    (⟨none,loadAddressInitial,stk⟩ : steinerUnaryLoadAddressMachine.Cfg))
  funext i
  by_cases out : i = 0
  · subst i; rfl
  · simp [steinerUnaryLoadAddressMachine,loadAddressTapes,out]

private theorem loadAddressInputBit (bit : Bool) (rest : List LoadAddressSymbol) (words : LoadAddressWords) :
    steinerUnaryLoadAddressMachine.step (loadAddressCfg (some .input) {words with live := some bit::rest}) =
      some (loadAddressCfg (some .input) {words with live := rest,archive := some bit::words.archive}) := by
  change some (⟨some .input,loadAddressInitial,Function.update (Function.update
    (loadAddressTapes {words with live := some bit::rest}) (loadAddressSlot .live) rest)
    (loadAddressSlot .archive) (some bit::words.archive)⟩ : steinerUnaryLoadAddressMachine.Cfg) = _
  rw [loadAddressWrite,loadAddressWrite]
  rfl

private theorem loadAddressInputEnd (rest : List LoadAddressSymbol) (words : LoadAddressWords) :
    steinerUnaryLoadAddressMachine.step (loadAddressCfg (some .input) {words with live := none::rest}) =
      some (loadAddressCfg (some (.move .archiveLookup)) {words with live := rest}) := by
  change some (⟨some (.move .archiveLookup),loadAddressInitial,Function.update
    (loadAddressTapes {words with live := none::rest}) (loadAddressSlot .live) rest⟩ : steinerUnaryLoadAddressMachine.Cfg) = _
  rw [loadAddressWrite]
  rfl

private def loadAddressInput (bits : List Bool) (rest : List LoadAddressSymbol) (words : LoadAddressWords) :
    LoadAddressRun (loadAddressCfg (some .input) {words with live := bits.map some++none::rest})
      (loadAddressCfg (some (.move .archiveLookup))
        {words with live := rest,archive := (bits.map some).reverse++words.archive}) (bits.length+1) := by
  induction bits generalizing words with
  | nil => exact loadAddressOne (loadAddressInputEnd rest words)
  | cons bit bits ih =>
    have first := loadAddressOne (loadAddressInputBit bit (bits.map some++none::rest) words)
    have tail := ih {words with archive := some bit::words.archive}
    simpa only [List.map_cons,List.cons_append,List.reverse_cons,List.append_assoc,List.singleton_append,List.nil_append,
      List.length_cons,Nat.add_comm] using loadAddressThen first tail

private def loadAddressPrepare (bits : List Bool) (lookup : List LoadAddressSymbol) :
    LoadAddressRun (initList steinerUnaryLoadAddressMachine (bits.map some++none::lookup))
      (loadAddressCfg (some loadAddressMultiplyStart) {live := bits.map some,lookup := lookup.reverse})
      (2*bits.length+lookup.length+3) := by
  let P := bits.map some
  have read := loadAddressInput bits lookup {}
  have save := loadAddressMove .archiveLookup lookup {archive := P.reverse}
  have feed := loadAddressMove .feedFactors P.reverse {lookup := lookup.reverse}
  simp only [List.append_nil] at read
  simp only [loadAddressMoveFrom,loadAddressMoveTo,loadAddressMoveNext,loadAddressPut,loadAddressGet,loadAddressPrepend,
    List.foldl_cons,List.foldl_nil,List.append_nil,List.reverse_reverse,List.length_reverse] at save feed
  rw [loadAddressInit]
  apply loadAddressWithin (loadAddressThen (loadAddressThen read save) feed)
  change bits.length+1+(lookup.length+1)+(P.length+1) ≤ _
  simp only [P,List.length_map]
  omega

private def loadAddressFeed (product lookup : List LoadAddressSymbol) :
    LoadAddressRun (loadAddressCfg (some (.move .archiveProduct)) {product := product,lookup := lookup.reverse})
      (loadAddressCfg (some loadAddressReadStart) {live := product++lookup}) (2*product.length+lookup.length+3) := by
  have archive := loadAddressMove .archiveProduct product {lookup := lookup.reverse}
  have lookupStep := loadAddressMove .feedLookup lookup.reverse {archive := product.reverse}
  have productStep := loadAddressMove .feedProduct product.reverse {live := lookup}
  simp only [loadAddressMoveFrom,loadAddressMoveTo,loadAddressMoveNext,loadAddressPut,loadAddressGet,loadAddressPrepend,
    List.foldl_cons,List.foldl_nil,List.append_nil,List.reverse_reverse,List.length_reverse] at archive lookupStep productStep
  apply loadAddressWithin (loadAddressThen (loadAddressThen archive lookupStep) productStep)
  omega

private theorem loadAddressExtraBelow (lookup : List LoadAddressSymbol) (i : Fin 9) (below : i.val < 7) :
    loadAddressTapes {lookup := lookup} i = [] := by
  have apart (j : Fin 9) (above : 7 ≤ j.val) : i ≠ j := by
    intro same; subst j; omega
  simp only [loadAddressTapes,apart 7 (by decide),apart 8 (by decide),ite_false,ite_self]

private noncomputable def loadAddressMounted {k : ℕ} {A L R : Type} (slot : Fin k ↪ Fin 9)
    (tag : StackMachineTag A LoadAddressSymbol L LoadAddressLabel R LoadAddressRegister)
    (returnTo : LoadAddressLabel) (lookup : List LoadAddressSymbol) (c : Turing.TM2.Cfg (fun _ : Fin k => A) L R) :
    steinerUnaryLoadAddressMachine.Cfg :=
  StackIndexEmbedding.configuration slot (loadAddressTapes {lookup := lookup}) (tag.returningConfiguration returnTo c)

private noncomputable def loadAddressMountRun {k : ℕ} {A L R : Type} (slot : Fin k ↪ Fin 9)
    (tag : StackMachineTag A LoadAddressSymbol L LoadAddressLabel R LoadAddressRegister)
    (returnTo : LoadAddressLabel) (lookup : List LoadAddressSymbol)
    (base : L → StackMachineTag.Program (Fin k) A L R)
    (code : LoadAddressLabel → StackMachineTag.Program (Fin k) LoadAddressSymbol LoadAddressLabel LoadAddressRegister)
    (tagged : ∀ l, code (tag.writeLabel l) = tag.returningStatement returnTo (base l))
    (mounted : ∀ l, loadAddressProgram (tag.writeLabel l) = StackIndexEmbedding.statement slot (code (tag.writeLabel l)))
    {a b : Turing.TM2.Cfg (fun _ : Fin k => A) L R} {time : ℕ}
    (run : EvalsToInTime (TM2.step base) a (some b) time) :
    LoadAddressRun (loadAddressMounted slot tag returnTo lookup a) (loadAddressMounted slot tag returnTo lookup b) time := by
  have move {c d : Turing.TM2.Cfg (fun _ : Fin k => A) L R} (step : TM2.step base c = some d) :
      steinerUnaryLoadAddressMachine.step (loadAddressMounted slot tag returnTo lookup c) =
        some (loadAddressMounted slot tag returnTo lookup d) := by
    have ret := tag.step_embedded_return returnTo tagged step
    have lift := StackIndexEmbedding.step_on slot (base := code) (loadAddressTapes {lookup := lookup})
      (tag.returningConfiguration returnTo c)
    rw [ret] at lift
    rcases c with ⟨label,r,stk⟩
    cases label with
    | none => contradiction
    | some l =>
      change some (TM2.stepAux (StackIndexEmbedding.statement slot (code (tag.writeLabel l))) _ _) = _ at lift
      rw [← mounted l] at lift
      exact lift
  have trace := iterate_map_some (loadAddressMounted slot tag returnTo lookup) move run.steps run.evals_in_steps
  exact ⟨⟨run.steps,trace⟩,run.steps_le_m⟩

private theorem loadAddressMountedTapes {k : ℕ} (slot : Fin k ↪ Fin 9) (below : ∀ i, (slot i).val < 7)
    (port : Fin k) (word lookup : List LoadAddressSymbol) (active : Fin k → List LoadAddressSymbol)
    (shape : ∀ i, active i = if i = port then word else []) :
    StackIndexEmbedding.tapesAt slot active (loadAddressTapes {lookup := lookup}) =
      Function.update (loadAddressTapes {lookup := lookup}) (slot port) word := by
  funext i
  by_cases used : ∃ j, slot j = i
  · obtain ⟨j,rfl⟩ := used
    rw [StackIndexEmbedding.tapesAt_image,shape]
    by_cases equal : j = port
    · subst j; simp
    · rw [Function.update_of_ne (slot.injective.ne equal),ite_eq_right equal,loadAddressExtraBelow _ _ (below j)]
  · have outside : ∀ j, slot j ≠ i := fun j eq => used ⟨j,eq⟩
    rw [StackIndexEmbedding.tapesAt_extra _ _ _ outside,Function.update_of_ne (outside port).symm]

private theorem loadAddressBoundary {k : ℕ} {A L R : Type} (slot : Fin k ↪ Fin 9) (below : ∀ i, (slot i).val < 7)
    (tag : StackMachineTag A LoadAddressSymbol L LoadAddressLabel R LoadAddressRegister) (returnTo label : LoadAddressLabel)
    (lookup : List LoadAddressSymbol) (words : LoadAddressWords) (port : Fin k) (word : List LoadAddressSymbol)
    (c : Turing.TM2.Cfg (fun _ : Fin k => A) L R)
    (labelEq : (tag.returningConfiguration returnTo c).l = some label) (registerEq : tag.writeRegister c.var = loadAddressInitial)
    (tapesEq : ∀ i, (c.stk i).map tag.writeSymbol = if i = port then word else [])
    (wordAt : Function.update (loadAddressTapes {lookup := lookup}) (slot port) word = loadAddressTapes words) :
    loadAddressMounted slot tag returnTo lookup c = loadAddressCfg (some label) words := by
  change (⟨(tag.returningConfiguration returnTo c).l,tag.writeRegister c.var,
    StackIndexEmbedding.tapesAt slot (fun i => (c.stk i).map tag.writeSymbol) (loadAddressTapes {lookup := lookup})⟩ :
    steinerUnaryLoadAddressMachine.Cfg) = _
  rw [labelEq,registerEq,loadAddressMountedTapes slot below port word lookup _ tapesEq,wordAt]
  rfl

private noncomputable def loadAddressMultiplyRun (lookup : List LoadAddressSymbol)
    {input output : List Bool} {time : ℕ} (run : TM2OutputsInTime LoadAddressMultiply input (some output) time) :
    LoadAddressRun (loadAddressCfg (some loadAddressMultiplyStart) {live := input.map some,lookup := lookup})
      (loadAddressCfg (some (.move .archiveProduct)) {product := output.map some,lookup := lookup}) time := by
  let returnTo : LoadAddressLabel := .move .archiveProduct
  have below (i : Fin 7) : (loadAddressMultiplySlots i).val < 7 := i.isLt
  have first := loadAddressBoundary loadAddressMultiplySlots below loadAddressMultiplyTag returnTo loadAddressMultiplyStart
    lookup {live := input.map some,lookup := lookup} 0 (input.map some) (initList LoadAddressMultiply input) rfl rfl (by
      intro i
      change (if i = 0 then input else []).map some = _
      split <;> rfl) (loadAddressWrite {lookup := lookup} .live (input.map some))
  have last := loadAddressBoundary loadAddressMultiplySlots below loadAddressMultiplyTag returnTo returnTo
    lookup {product := output.map some,lookup := lookup} 4 (output.map some) (haltList LoadAddressMultiply output) rfl rfl (by
      intro i
      change (if i = 4 then output else []).map some = _
      split <;> rfl) (loadAddressWrite {lookup := lookup} .product (output.map some))
  have lifted := loadAddressMountRun loadAddressMultiplySlots loadAddressMultiplyTag returnTo lookup LoadAddressMultiply.m
    loadAddressMultiplyCode (fun _ => rfl) (fun _ => rfl) run
  rw [first,last] at lifted
  exact lifted

private noncomputable def loadAddressLookupRun {input output : List LoadAddressSymbol} {time : ℕ}
    (run : TM2OutputsInTime LoadAddressRead input (some output) time) :
    LoadAddressRun (loadAddressCfg (some loadAddressReadStart) {live := input})
      (haltList steinerUnaryLoadAddressMachine output) (time+1) := by
  have below (i : Fin 3) : (loadAddressReadSlots i).val < 7 := i.isLt.trans_le (by decide)
  have first := loadAddressBoundary loadAddressReadSlots below loadAddressReadTag .finish loadAddressReadStart
    [] {live := input} 0 input (initList LoadAddressRead input) rfl rfl (by
      intro i
      change ((initList LoadAddressRead input).stk i).map id = _
      rw [List.map_id]
      rfl) (loadAddressWrite {} .live input)
  have last := loadAddressBoundary loadAddressReadSlots below loadAddressReadTag .finish .finish
    [] {live := output} 0 output (haltList LoadAddressRead output) rfl rfl (by
      intro i
      change ((haltList LoadAddressRead output).stk i).map id = _
      rw [List.map_id]
      rfl) (loadAddressWrite {} .live output)
  have lifted := loadAddressMountRun loadAddressReadSlots loadAddressReadTag .finish [] LoadAddressRead.m
    loadAddressReadCode (fun _ => rfl) (fun _ => rfl) run
  rw [first,last] at lifted
  rw [loadAddressHalt]
  exact loadAddressThen lifted (loadAddressOne rfl)

private theorem loadAddressFactorSize (base row : ℕ) : (encodeSteinerUnaryFactorProduct [base,row]).length = base+row+2 := by
  change ((List.replicate base true++[false])++((List.replicate row true++[false])++[])).length = _
  simp only [List.length_append,List.length_replicate,List.length_singleton,List.length_nil,Nat.add_zero]
  omega

private theorem loadAddressProduct (base row : ℕ) :
    (steinerUnaryFactorProductAnswer [base,row]).map some = List.replicate (base*row) (some true) := by
  change (List.replicate ([base,row] : List ℕ).prod true).map some = _
  simp only [List.prod_cons,List.prod_nil,mul_one,List.map_replicate]

private theorem loadAddressQuery (cells : List (List Bool)) (base row column : ℕ) :
    encodeSteinerUnaryBitWordLookup cells (column+base*row) =
      (steinerUnaryFactorProductAnswer [base,row]).map some++encodeSteinerUnaryBitWordLookup cells column := by
  rw [loadAddressProduct,encodeSteinerUnaryBitWordLookup,encodeSteinerUnaryBitWordLookup,Nat.add_comm column (base*row),
    List.replicate_add,List.append_assoc]

private theorem loadAddressEvalMono (p : Polynomial ℕ) : Monotone p.eval := by
  intro x y bound
  change p.eval x ≤ p.eval y
  rw [Polynomial.eval_eq_sum_range,Polynomial.eval_eq_sum_range]
  exact Finset.sum_le_sum (fun _ _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left bound _))

/-- A product of two supplied unary factors has quadratic length in the original frame. -/
noncomputable def steinerUnaryLoadAddressTime (size : ℕ) : ℕ :=
  (steinerUnaryFactorProductMachine_polytime 2).time.eval size+5*(size*size)+6*size+11

/-- The native multiplier and word reader use exactly the original row-major address. -/
noncomputable def steinerUnaryLoadAddressMachine_run (cells : List (List Bool)) (base row column : ℕ) :
    let input := encodeSteinerUnaryLoadAddress cells base row column
    TM2OutputsInTime steinerUnaryLoadAddressMachine input (some (steinerUnaryLoadAddressAnswer cells base row column))
      (steinerUnaryLoadAddressTime input.length) := by
  let P := encodeSteinerUnaryFactorProduct [base,row]
  let L := encodeSteinerUnaryBitWordLookup cells column
  let M := steinerUnaryFactorProductAnswer [base,row]
  let Q := M.map some
  let I := encodeSteinerUnaryLoadAddress cells base row column
  let J := encodeSteinerUnaryBitWordLookup cells (column+base*row)
  let X := I.length
  let p := (steinerUnaryFactorProductMachine_polytime 2).time
  have shape : J = Q++L := loadAddressQuery cells base row column
  have size : X = P.length+L.length+1 := by
    change (P.map some++none::L).length = _
    simp only [List.length_append,List.length_cons,List.length_map]
    omega
  have factorSize := loadAddressFactorSize base row
  change P.length = base+row+2 at factorSize
  have factorsFit : P.length ≤ X := by omega
  have baseFits : base ≤ X := by omega
  have rowFits : row ≤ X := by omega
  have productSize : Q.length = base*row := by
    change ((steinerUnaryFactorProductAnswer [base,row]).map some).length = _
    rw [loadAddressProduct,List.length_replicate]
  have productFits : Q.length ≤ X*X := productSize ▸ Nat.mul_le_mul baseFits rowFits
  have querySize : J.length = Q.length+L.length := by rw [shape,List.length_append]
  have transitionLimit := loadAddressEvalMono p factorsFit
  change p.eval P.length ≤ p.eval X at transitionLimit
  have start := loadAddressPrepare P L
  have multiply := steinerUnaryFactorProductMachine_run [base,row]
  change TM2OutputsInTime LoadAddressMultiply P (some M) (steinerUnaryFactorProductTime 2 P.length) at multiply
  rw [← steinerUnaryFactorProductTime_eval 2 P.length] at multiply
  have evaluated := loadAddressMultiplyRun L.reverse multiply
  have prepare := loadAddressFeed Q L
  rw [← shape] at prepare
  have read := loadAddressLookupRun (steinerUnaryBitWordLookupMachine_run cells (column+base*row))
  have all := loadAddressThen (loadAddressThen (loadAddressThen start evaluated) prepare) read
  change TM2OutputsInTime steinerUnaryLoadAddressMachine I (some (steinerUnaryLoadAddressAnswer cells base row column))
    (steinerUnaryLoadAddressTime X)
  apply loadAddressWithin all
  change 2*P.length+L.length+3+p.eval P.length+(2*Q.length+L.length+3)+(3*J.length+5+1) ≤
    p.eval X+5*(X*X)+6*X+11
  omega

/-- The address preparation and binary read have a uniform transition polynomial. -/
noncomputable def steinerUnaryLoadAddressMachine_polytime :
    TM2ComputableInPolyTime
      (fun input : List (List Bool) × ℕ × ℕ × ℕ => encodeSteinerUnaryLoadAddress input.1 input.2.1 input.2.2.1 input.2.2.2)
      id (fun input => steinerUnaryLoadAddressAnswer input.1 input.2.1 input.2.2.1 input.2.2.2) where
  tm := steinerUnaryLoadAddressMachine
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time := (steinerUnaryFactorProductMachine_polytime 2).time+Polynomial.C 5*(Polynomial.X*Polynomial.X)+
    Polynomial.C 6*Polynomial.X+Polynomial.C 11
  outputsFun input := by
    simpa only [Equiv.refl,List.map_id_fun,id_eq,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X,
      steinerUnaryLoadAddressTime] using steinerUnaryLoadAddressMachine_run input.1 input.2.1 input.2.2.1 input.2.2.2

end OnlineReachabilityPreservers
