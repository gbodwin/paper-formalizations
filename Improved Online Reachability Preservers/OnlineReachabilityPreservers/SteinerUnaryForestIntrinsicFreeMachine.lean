import OnlineReachabilityPreservers.SteinerUnaryForestIntrinsicCapacities

/-! Select the permanent free links from the counted forest size and its startup mask. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev IntrinsicFreeSymbol := SteinerForestArcHeaderSymbol
private def intrinsicFreeMark : IntrinsicFreeSymbol := .inl ()
private def intrinsicFreeBit (value : Bool) : IntrinsicFreeSymbol := .inr (some value)
private def intrinsicFreeBits (mask : List Bool) : List IntrinsicFreeSymbol := mask.map intrinsicFreeBit
private def intrinsicFreeZeros (count : ℕ) : List IntrinsicFreeSymbol := List.replicate count (intrinsicFreeBit false)
private def intrinsicFreeKeys (size : ℕ) : List IntrinsicFreeSymbol := (steinerUnaryArcEnumerationAnswer size).map Sum.inr
private def intrinsicFreeCount (size : ℕ) : List IntrinsicFreeSymbol := (encodeSteinerUnaryArcEnumerationInput size).map Sum.inr

/-- A counted vertex field precedes the exact startup flags in canonical pair order. -/
def encodeSteinerUnaryForestIntrinsicFreeInput (size : ℕ) (mask : List Bool) : List IntrinsicFreeSymbol :=
  intrinsicFreeCount size ++ intrinsicFreeMark :: intrinsicFreeBits mask

/-- The native answer is the ordered unary arc stream of permanent zero-price links. -/
def steinerUnaryForestIntrinsicFreeAnswer {n : ℕ} (G : Arcs (Fin n)) (h : ℕ) : List IntrinsicFreeSymbol :=
  (encodeSteinerUnaryArcRows ((steinerForestIndexedIntrinsicFreeRows G h).map steinerUnaryArcValues)).map Sum.inr

/-- Enumerated keys and one live mask form the existing selection input with both attachment columns false. -/
theorem encodeSteinerUnaryForestIntrinsicFreeSelection {n : ℕ} (G : Arcs (Fin n)) (h : ℕ) :
    let mask := steinerForestZeroPriceFlags (steinerForestOrderedCopiedWeights G h)
    let zeros := intrinsicFreeZeros mask.length
    encodeSteinerUnaryForestFreeRows (steinerForestIntrinsicFreeSelection G h) =
      intrinsicFreeKeys (steinerForestNetworkSize n h) ++ intrinsicFreeMark ::
        (intrinsicFreeBits mask ++ intrinsicFreeMark :: (zeros ++ intrinsicFreeMark :: zeros)) := by
  let mask := steinerForestZeroPriceFlags (steinerForestOrderedCopiedWeights G h)
  let rows := steinerForestIntrinsicFreeSelection G h
  let keys := steinerAllArcQueries (steinerForestNetworkSize n h)
  have exact : rows.map SteinerForestFreeRow.intrinsic = mask := steinerForestIntrinsicFreeSelection_mask G h
  have length : rows.length = mask.length := by rw [← exact,List.length_map]
  have keyOrder : rows.map SteinerForestFreeRow.ranks = keys.map steinerUnaryArcValues := by
    simp only [rows,steinerForestIntrinsicFreeSelection,keys,List.map_map]
    rfl
  have noEntry : rows.map (intrinsicFreeBit ∘ SteinerForestFreeRow.entry) = intrinsicFreeZeros rows.length := by
    simp only [rows,steinerForestIntrinsicFreeSelection,List.map_map,List.length_map]
    change keys.map (fun _ => intrinsicFreeBit false) = _
    simp [intrinsicFreeZeros,keys]
  have noExit : rows.map (intrinsicFreeBit ∘ SteinerForestFreeRow.exit) = intrinsicFreeZeros rows.length := by
    simp only [rows,steinerForestIntrinsicFreeSelection,List.map_map,List.length_map]
    change keys.map (fun _ => intrinsicFreeBit false) = _
    simp [intrinsicFreeZeros,keys]
  change (encodeSteinerUnaryArcRows (rows.map SteinerForestFreeRow.ranks)).map Sum.inr ++ intrinsicFreeMark ::
    (rows.map (intrinsicFreeBit ∘ SteinerForestFreeRow.intrinsic) ++ intrinsicFreeMark ::
      (rows.map (intrinsicFreeBit ∘ SteinerForestFreeRow.entry) ++ intrinsicFreeMark ::
        rows.map (intrinsicFreeBit ∘ SteinerForestFreeRow.exit))) = _
  rw [keyOrder,noEntry,noExit,length,← List.map_map,exact]
  rfl

private abbrev IntrinsicFreeEnum := steinerUnaryArcEnumerationMachine
private abbrev IntrinsicFreeSelect := steinerUnaryForestFreeRowsMachine
private instance : Fintype IntrinsicFreeEnum.Λ := IntrinsicFreeEnum.ΛFin
private instance : Fintype IntrinsicFreeEnum.σ := IntrinsicFreeEnum.σFin
private instance : Fintype IntrinsicFreeSelect.Λ := IntrinsicFreeSelect.ΛFin
private instance : Fintype IntrinsicFreeSelect.σ := IntrinsicFreeSelect.σFin

private inductive IntrinsicFreeLabel where
  | readCount | enumerate (state : IntrinsicFreeEnum.Λ) | parkKeys | scanMask
  | restoreExit | restoreEntry | restoreMask | restoreKeys | select (state : IntrinsicFreeSelect.Λ) | finish
  deriving Fintype

private abbrev IntrinsicFreeRegister := Option IntrinsicFreeSymbol × IntrinsicFreeEnum.σ × IntrinsicFreeSelect.σ
private abbrev IntrinsicFreeTapes := Fin 12 → List IntrinsicFreeSymbol
private abbrev IntrinsicFreeCode := StackMachineTag.Program (Fin 12) IntrinsicFreeSymbol IntrinsicFreeLabel IntrinsicFreeRegister

private def intrinsicFreeRegister (symbol : Option IntrinsicFreeSymbol) : IntrinsicFreeRegister :=
  (symbol,IntrinsicFreeEnum.initialState,IntrinsicFreeSelect.initialState)
private def intrinsicFreeInitial := intrinsicFreeRegister none
private def intrinsicFreeEnumSlots : Fin 5 ↪ Fin 12 := Fin.castLEEmb (by decide)
private def intrinsicFreeSelectSlots : Fin 7 ↪ Fin 12 := Fin.castLEEmb (by decide)

private def intrinsicFreeEnumTag : StackMachineTag (Option Bool) IntrinsicFreeSymbol
    IntrinsicFreeEnum.Λ IntrinsicFreeLabel IntrinsicFreeEnum.σ IntrinsicFreeRegister where
  writeSymbol := Sum.inr
  readSymbol := Sum.getRight?
  writeLabel := .enumerate
  writeRegister state := (none,state,IntrinsicFreeSelect.initialState)
  readRegister state := state.2.1
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def intrinsicFreeSelectTag : StackMachineTag IntrinsicFreeSymbol IntrinsicFreeSymbol
    IntrinsicFreeSelect.Λ IntrinsicFreeLabel IntrinsicFreeSelect.σ IntrinsicFreeRegister where
  writeSymbol := id
  readSymbol := some
  writeLabel := .select
  writeRegister state := (none,IntrinsicFreeEnum.initialState,state)
  readRegister state := state.2.2
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def intrinsicFreeMove (source destination : Fin 12) (apart : source ≠ destination)
    (boundary : Option IntrinsicFreeSymbol) (insert : List IntrinsicFreeSymbol) (again after : IntrinsicFreeLabel) :
    StackPrefixMove (Fin 12) IntrinsicFreeSymbol IntrinsicFreeLabel IntrinsicFreeRegister where
  source := source
  destination := destination
  apart := apart
  delimiter := boundary
  insert := insert
  again := again
  after := some after
  initial := intrinsicFreeInitial
  record := intrinsicFreeRegister
  read := Prod.fst
  read_record _ := rfl

private def intrinsicFreeReadCount := intrinsicFreeMove 7 0 (by decide) (some intrinsicFreeMark) [] .readCount
  (.enumerate IntrinsicFreeEnum.main)
private def intrinsicFreeParkKeys := intrinsicFreeMove 0 8 (by decide) none [] .parkKeys .scanMask
private def intrinsicFreeRestoreExit := intrinsicFreeMove 11 0 (by decide) none [intrinsicFreeMark] .restoreExit .restoreEntry
private def intrinsicFreeRestoreEntry := intrinsicFreeMove 10 0 (by decide) none [intrinsicFreeMark] .restoreEntry .restoreMask
private def intrinsicFreeRestoreMask := intrinsicFreeMove 9 0 (by decide) none [intrinsicFreeMark] .restoreMask .restoreKeys
private def intrinsicFreeRestoreKeys := intrinsicFreeMove 8 0 (by decide) none [] .restoreKeys (.select IntrinsicFreeSelect.main)

private def intrinsicFreeNext (label : IntrinsicFreeLabel) : IntrinsicFreeCode :=
  load (fun _ => intrinsicFreeInitial) (goto fun _ => label)

private def intrinsicFreeProgram : IntrinsicFreeLabel → IntrinsicFreeCode
  | .readCount => intrinsicFreeReadCount.code
  | .enumerate state => StackIndexEmbedding.statement intrinsicFreeEnumSlots
    (intrinsicFreeEnumTag.returningStatement .parkKeys (IntrinsicFreeEnum.m state))
  | .parkKeys => intrinsicFreeParkKeys.code
  | .scanMask => pop 7 (fun _ seen => intrinsicFreeRegister seen) <|
    branch (fun register => register.1.isSome)
      (push 9 (fun register => register.1.getD intrinsicFreeMark) <|
        push 10 (fun _ => intrinsicFreeBit false) <|
        push 11 (fun _ => intrinsicFreeBit false) <|
        intrinsicFreeNext .scanMask)
      (intrinsicFreeNext .restoreExit)
  | .restoreExit => intrinsicFreeRestoreExit.code
  | .restoreEntry => intrinsicFreeRestoreEntry.code
  | .restoreMask => intrinsicFreeRestoreMask.code
  | .restoreKeys => intrinsicFreeRestoreKeys.code
  | .select state => StackIndexEmbedding.statement intrinsicFreeSelectSlots
    (intrinsicFreeSelectTag.returningStatement .finish (IntrinsicFreeSelect.m state))
  | .finish => load (fun _ => intrinsicFreeInitial) halt

/-- Generate the canonical pair keys, attach the permanent mask, and run the native selector. -/
abbrev steinerUnaryForestIntrinsicFreeMachine : FinTM2 where
  K := Fin 12
  k₀ := 7
  k₁ := 6
  Γ _ := IntrinsicFreeSymbol
  Λ := IntrinsicFreeLabel
  σ := IntrinsicFreeRegister
  m := intrinsicFreeProgram
  main := .readCount
  initialState := intrinsicFreeInitial

private def intrinsicFreeEmpty : IntrinsicFreeTapes := fun _ => []
private def intrinsicFreeAt (port : Fin 12) (word : List IntrinsicFreeSymbol) : IntrinsicFreeTapes :=
  Function.update intrinsicFreeEmpty port word
private def intrinsicFreeCfg (label : Option IntrinsicFreeLabel) (tapes : IntrinsicFreeTapes) : steinerUnaryForestIntrinsicFreeMachine.Cfg :=
  ⟨label,intrinsicFreeInitial,tapes⟩
private abbrev IntrinsicFreeRun (a b : steinerUnaryForestIntrinsicFreeMachine.Cfg) (clock : ℕ) :=
  EvalsToInTime steinerUnaryForestIntrinsicFreeMachine.step a (some b) clock

private def intrinsicFreeOne {a b : steinerUnaryForestIntrinsicFreeMachine.Cfg}
    (transition : steinerUnaryForestIntrinsicFreeMachine.step a = some b) : IntrinsicFreeRun a b 1 :=
  ⟨⟨1,transition⟩,le_rfl⟩
private def intrinsicFreeThen {a b c : steinerUnaryForestIntrinsicFreeMachine.Cfg} {first second : ℕ}
    (left : IntrinsicFreeRun a b first) (right : IntrinsicFreeRun b c second) : IntrinsicFreeRun a c (first+second) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ left right

private def intrinsicFreeReadRun (size : ℕ) (mask : List Bool) :
    let raw := encodeSteinerUnaryForestIntrinsicFreeInput size mask
    IntrinsicFreeRun (intrinsicFreeCfg (some .readCount) (intrinsicFreeAt 7 raw))
      (intrinsicFreeCfg (some (.enumerate IntrinsicFreeEnum.main))
        (Function.update (intrinsicFreeAt 7 (intrinsicFreeBits mask)) 0 (intrinsicFreeCount size))) (size+1) := by
  let tally := intrinsicFreeCount size
  let source := intrinsicFreeAt 7 (encodeSteinerUnaryForestIntrinsicFreeInput size mask)
  have allowed (symbol : IntrinsicFreeSymbol) (present : symbol ∈ tally) : intrinsicFreeReadCount.accept (some symbol) = true := by
    obtain ⟨item,_,rfl⟩ := List.mem_map.mp present
    rfl
  have read := intrinsicFreeReadCount.run (host := intrinsicFreeProgram) rfl tally (intrinsicFreeMark::intrinsicFreeBits mask) source
    rfl allowed rfl
  have reversed : tally.reverse = tally := by
    simp [tally,intrinsicFreeCount,encodeSteinerUnaryArcEnumerationInput,List.map_replicate]
  have empty : source 0 = [] := rfl
  have tapes : intrinsicFreeReadCount.afterTapes tally (intrinsicFreeMark::intrinsicFreeBits mask) source =
      Function.update (intrinsicFreeAt 7 (intrinsicFreeBits mask)) 0 tally := by
    change Function.update (Function.update source (0 : Fin 12) ([]++tally.reverse++source 0)) 7 (intrinsicFreeBits mask) = _
    rw [reversed,empty,List.nil_append,List.append_nil,Function.update_comm (by decide : (0 : Fin 12) ≠ 7)]
    unfold source intrinsicFreeAt
    rw [Function.update_idem]
  rw [tapes] at read
  change IntrinsicFreeRun (intrinsicFreeCfg (some .readCount) source)
    (intrinsicFreeCfg (some (.enumerate IntrinsicFreeEnum.main)) (Function.update (intrinsicFreeAt 7 (intrinsicFreeBits mask)) 0 tally))
    (tally.length+1) at read
  have length : tally.length = size := by
    simp only [tally,intrinsicFreeCount,encodeSteinerUnaryArcEnumerationInput,List.length_map,List.length_replicate]
  rw [length] at read
  exact read

private noncomputable def intrinsicFreeEnumerateRun (size : ℕ) (mask : List Bool) :
    let passive := intrinsicFreeAt 7 (intrinsicFreeBits mask)
    IntrinsicFreeRun (intrinsicFreeCfg (some (.enumerate IntrinsicFreeEnum.main)) (Function.update passive 0 (intrinsicFreeCount size)))
      (intrinsicFreeCfg (some .parkKeys) (Function.update passive 0 (intrinsicFreeKeys size))) (2*size^3+5*size^2+6*size+3) := by
  let passive := intrinsicFreeAt 7 (intrinsicFreeBits mask)
  have vacant (port : Fin 5) : passive (intrinsicFreeEnumSlots port) = [] := by fin_cases port <;> rfl
  let first := StackIndexEmbedding.mountedReturn_mappedSingleton intrinsicFreeEnumSlots intrinsicFreeEnumTag .parkKeys passive vacant
    (initList IntrinsicFreeEnum (encodeSteinerUnaryArcEnumerationInput size)) 0 (encodeSteinerUnaryArcEnumerationInput size)
    (.enumerate IntrinsicFreeEnum.main) intrinsicFreeInitial rfl rfl (fun _ => rfl)
  let last := StackIndexEmbedding.mountedReturn_mappedSingleton intrinsicFreeEnumSlots intrinsicFreeEnumTag .parkKeys passive vacant
    (haltList IntrinsicFreeEnum (steinerUnaryArcEnumerationAnswer size)) 0 (steinerUnaryArcEnumerationAnswer size)
    .parkKeys intrinsicFreeInitial rfl rfl (fun _ => rfl)
  have run := StackIndexEmbedding.mountedReturn_run intrinsicFreeEnumSlots intrinsicFreeEnumTag .parkKeys passive
    (base := IntrinsicFreeEnum.m) (host := intrinsicFreeProgram) (fun _ => rfl) (steinerUnaryArcEnumerationMachine_run size)
  rw [first,last] at run
  exact run

private def intrinsicFreeColumns (keys raw mask entry exit : List IntrinsicFreeSymbol) : IntrinsicFreeTapes :=
  Function.update (Function.update (Function.update (Function.update (intrinsicFreeAt 8 keys) 7 raw) 9 mask) 10 entry) 11 exit

private def intrinsicFreeParkRun (keys mask : List IntrinsicFreeSymbol) :
    IntrinsicFreeRun (intrinsicFreeCfg (some .parkKeys) (Function.update (intrinsicFreeAt 7 mask) 0 keys))
      (intrinsicFreeCfg (some .scanMask) (intrinsicFreeColumns keys.reverse mask [] [] [])) (keys.length+1) := by
  let source := Function.update (intrinsicFreeAt 7 mask) 0 keys
  have move := intrinsicFreeParkKeys.runAll (host := intrinsicFreeProgram) rfl keys source rfl rfl
  have parked : intrinsicFreeParkKeys.afterTapes keys [] source = intrinsicFreeColumns keys.reverse mask [] [] [] := by
    funext port
    fin_cases port <;> simp [source,intrinsicFreeColumns,intrinsicFreeAt,StackPrefixMove.afterTapes,intrinsicFreeParkKeys,
      intrinsicFreeMove,Function.update,intrinsicFreeEmpty]
  rw [parked] at move
  exact move

private def intrinsicFreeScanRun (keys mask seen entry exit : List IntrinsicFreeSymbol) :
    IntrinsicFreeRun (intrinsicFreeCfg (some .scanMask) (intrinsicFreeColumns keys mask seen entry exit))
      (intrinsicFreeCfg (some .restoreExit) (intrinsicFreeColumns keys [] (mask.reverse++seen)
        (intrinsicFreeZeros mask.length++entry) (intrinsicFreeZeros mask.length++exit))) (mask.length+1) := by
  induction mask generalizing seen entry exit with
  | nil =>
    apply intrinsicFreeOne
    change some (TM2.stepAux (intrinsicFreeProgram .scanMask) intrinsicFreeInitial (intrinsicFreeColumns keys [] seen entry exit)) = _
    have empty : intrinsicFreeColumns keys [] seen entry exit 7 = [] := rfl
    simp only [intrinsicFreeProgram,TM2.stepAux,empty,List.head?_nil,List.tail_nil,intrinsicFreeRegister,Option.isSome_none,
      Bool.cond_false,intrinsicFreeNext,intrinsicFreeZeros,List.length_nil,List.replicate_zero,List.nil_append,List.reverse_nil]
    have same : Function.update (intrinsicFreeColumns keys [] seen entry exit) 7 [] = intrinsicFreeColumns keys [] seen entry exit :=
      (congrArg (Function.update (intrinsicFreeColumns keys [] seen entry exit) 7) empty.symm).trans (Function.update_eq_self _ _)
    rw [same]
    rfl
  | cons value mask ih =>
    have one : IntrinsicFreeRun (intrinsicFreeCfg (some .scanMask) (intrinsicFreeColumns keys (value::mask) seen entry exit))
        (intrinsicFreeCfg (some .scanMask) (intrinsicFreeColumns keys mask (value::seen)
          (intrinsicFreeBit false::entry) (intrinsicFreeBit false::exit))) 1 := by
      apply intrinsicFreeOne
      change some (TM2.stepAux (intrinsicFreeProgram .scanMask) intrinsicFreeInitial
        (intrinsicFreeColumns keys (value::mask) seen entry exit)) = _
      have head : intrinsicFreeColumns keys (value::mask) seen entry exit 7 = value::mask := rfl
      simp only [intrinsicFreeProgram,TM2.stepAux,head,List.head?_cons,List.tail_cons,intrinsicFreeRegister,Option.isSome_some,
        Bool.cond_true,Option.getD_some,intrinsicFreeNext]
      change some (⟨some .scanMask,intrinsicFreeInitial,_⟩ : steinerUnaryForestIntrinsicFreeMachine.Cfg) =
        some (⟨some .scanMask,intrinsicFreeInitial,_⟩ : steinerUnaryForestIntrinsicFreeMachine.Cfg)
      congr 2
      funext port
      fin_cases port <;> simp [intrinsicFreeColumns,intrinsicFreeAt,intrinsicFreeEmpty,Function.update]
    have more := ih (value::seen) (intrinsicFreeBit false::entry) (intrinsicFreeBit false::exit)
    have appendZeros (tail : List IntrinsicFreeSymbol) :
        intrinsicFreeZeros mask.length ++ intrinsicFreeBit false :: tail = intrinsicFreeZeros (mask.length+1) ++ tail := by
      rw [intrinsicFreeZeros,intrinsicFreeZeros,List.replicate_succ',List.append_assoc,List.singleton_append]
    rw [appendZeros,appendZeros] at more
    simpa only [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,Nat.add_left_comm,Nat.add_comm] using
      intrinsicFreeThen one more

private def intrinsicFreeRestoreRun (keys mask : List IntrinsicFreeSymbol) :
    let zeros := intrinsicFreeZeros mask.length
    let full := keys++intrinsicFreeMark::(mask++intrinsicFreeMark::(zeros++intrinsicFreeMark::zeros))
    IntrinsicFreeRun (intrinsicFreeCfg (some .restoreExit) (intrinsicFreeColumns keys.reverse [] mask.reverse zeros zeros))
      (intrinsicFreeCfg (some (.select IntrinsicFreeSelect.main)) (intrinsicFreeAt 0 full)) (3*mask.length+keys.length+4) := by
  let zeros := intrinsicFreeZeros mask.length
  let before := intrinsicFreeColumns keys.reverse [] mask.reverse zeros zeros
  let afterExit := intrinsicFreeRestoreExit.afterTapes zeros [] before
  let afterEntry := intrinsicFreeRestoreEntry.afterTapes zeros [] afterExit
  let afterMask := intrinsicFreeRestoreMask.afterTapes mask.reverse [] afterEntry
  have exit := intrinsicFreeRestoreExit.runAll (host := intrinsicFreeProgram) rfl zeros before rfl rfl
  have entry := intrinsicFreeRestoreEntry.runAll (host := intrinsicFreeProgram) rfl zeros afterExit rfl rfl
  have flags := intrinsicFreeRestoreMask.runAll (host := intrinsicFreeProgram) rfl mask.reverse afterEntry rfl rfl
  have pairs := intrinsicFreeRestoreKeys.runAll (host := intrinsicFreeProgram) rfl keys.reverse afterMask rfl rfl
  have exact : intrinsicFreeRestoreKeys.afterTapes keys.reverse [] afterMask =
      intrinsicFreeAt 0 (keys++intrinsicFreeMark::(mask++intrinsicFreeMark::(zeros++intrinsicFreeMark::zeros))) := by
    funext port
    fin_cases port <;> simp [afterMask,afterEntry,afterExit,before,StackPrefixMove.afterTapes,intrinsicFreeRestoreKeys,
      intrinsicFreeRestoreMask,intrinsicFreeRestoreEntry,intrinsicFreeRestoreExit,intrinsicFreeMove,intrinsicFreeColumns,
      intrinsicFreeAt,intrinsicFreeEmpty,Function.update,zeros,intrinsicFreeZeros]
  rw [exact] at pairs
  have run := intrinsicFreeThen (intrinsicFreeThen (intrinsicFreeThen
    (show IntrinsicFreeRun _ _ _ from exit) (show IntrinsicFreeRun _ _ _ from entry))
      (show IntrinsicFreeRun _ _ _ from flags)) (show IntrinsicFreeRun _ _ _ from pairs)
  refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
  simp only [zeros,intrinsicFreeZeros,List.length_replicate,List.length_reverse]
  omega

private noncomputable def intrinsicFreeSelectRun (rows : List SteinerForestFreeRow) :
    let task := encodeSteinerUnaryForestFreeRows rows
    let answer := steinerUnaryForestFreeRowsAnswer rows
    IntrinsicFreeRun (intrinsicFreeCfg (some (.select IntrinsicFreeSelect.main)) (intrinsicFreeAt 0 task))
      (intrinsicFreeCfg (some .finish) (intrinsicFreeAt 6 answer)) (4*task.length) := by
  let task := encodeSteinerUnaryForestFreeRows rows
  let answer := steinerUnaryForestFreeRowsAnswer rows
  have vacant (port : Fin 7) : intrinsicFreeEmpty (intrinsicFreeSelectSlots port) = [] := rfl
  have first := StackIndexEmbedding.mountedReturn_singleton intrinsicFreeSelectSlots intrinsicFreeSelectTag .finish
    intrinsicFreeEmpty vacant rfl (initList IntrinsicFreeSelect task) 0 task (.select IntrinsicFreeSelect.main) intrinsicFreeInitial rfl rfl (fun _ => rfl)
  have last := StackIndexEmbedding.mountedReturn_singleton intrinsicFreeSelectSlots intrinsicFreeSelectTag .finish
    intrinsicFreeEmpty vacant rfl (haltList IntrinsicFreeSelect answer) 6 answer .finish intrinsicFreeInitial rfl rfl (fun _ => rfl)
  have run := StackIndexEmbedding.mountedReturn_run intrinsicFreeSelectSlots intrinsicFreeSelectTag .finish intrinsicFreeEmpty
    (base := IntrinsicFreeSelect.m) (host := intrinsicFreeProgram) (fun _ => rfl) (steinerUnaryForestFreeRowsMachine_run rows)
  rw [first,last] at run
  exact run

/-- Generating the pair stream dominates the cubic bound in the unary input length. -/
def steinerUnaryForestIntrinsicFreeTime (X : ℕ) : ℕ := 8*X^3+11*X^2+23*X+23

/-- The actual original startup mask produces the precise intrinsic key stream. -/
noncomputable def steinerUnaryForestIntrinsicFreeMachine_run {n : ℕ} (G : Arcs (Fin n)) (h : ℕ) :
    let size := steinerForestNetworkSize n h
    let mask := steinerForestZeroPriceFlags (steinerForestOrderedCopiedWeights G h)
    let raw := encodeSteinerUnaryForestIntrinsicFreeInput size mask
    TM2OutputsInTime steinerUnaryForestIntrinsicFreeMachine raw (some (steinerUnaryForestIntrinsicFreeAnswer G h))
      (steinerUnaryForestIntrinsicFreeTime raw.length) := by
  let size := steinerForestNetworkSize n h
  let mask := steinerForestZeroPriceFlags (steinerForestOrderedCopiedWeights G h)
  let bits := intrinsicFreeBits mask
  let keys := intrinsicFreeKeys size
  let raw := encodeSteinerUnaryForestIntrinsicFreeInput size mask
  let answer := steinerUnaryForestIntrinsicFreeAnswer G h
  let task := encodeSteinerUnaryForestFreeRows (steinerForestIntrinsicFreeSelection G h)
  have read := intrinsicFreeReadRun size mask
  have enumerate := intrinsicFreeEnumerateRun size mask
  have park := intrinsicFreeParkRun keys bits
  have scan := intrinsicFreeScanRun keys.reverse bits [] [] []
  simp only [List.append_nil] at scan
  have frame := intrinsicFreeRestoreRun keys bits
  have select := intrinsicFreeSelectRun (steinerForestIntrinsicFreeSelection G h)
  have shape : task = keys++intrinsicFreeMark::(bits++intrinsicFreeMark::
      (intrinsicFreeZeros bits.length++intrinsicFreeMark::intrinsicFreeZeros bits.length)) := by
    simpa only [task,size,mask,bits,keys,intrinsicFreeBits,List.length_map] using encodeSteinerUnaryForestIntrinsicFreeSelection G h
  change IntrinsicFreeRun (intrinsicFreeCfg (some .restoreExit)
    (intrinsicFreeColumns keys.reverse [] bits.reverse (intrinsicFreeZeros bits.length) (intrinsicFreeZeros bits.length)))
    (intrinsicFreeCfg (some (.select IntrinsicFreeSelect.main))
      (intrinsicFreeAt 0 (keys++intrinsicFreeMark::(bits++intrinsicFreeMark::
        (intrinsicFreeZeros bits.length++intrinsicFreeMark::intrinsicFreeZeros bits.length))))) (3*bits.length+keys.length+4) at frame
  rw [← shape] at frame
  have exact : steinerUnaryForestFreeRowsAnswer (steinerForestIntrinsicFreeSelection G h) = answer :=
    steinerForestIntrinsicFreeSelection_answer G h
  change IntrinsicFreeRun _ (intrinsicFreeCfg (some .finish)
    (intrinsicFreeAt 6 (steinerUnaryForestFreeRowsAnswer (steinerForestIntrinsicFreeSelection G h)))) (4*task.length) at select
  rw [exact] at select
  have finish : IntrinsicFreeRun (intrinsicFreeCfg (some .finish) (intrinsicFreeAt 6 answer))
      (haltList steinerUnaryForestIntrinsicFreeMachine answer) 1 := by
    apply intrinsicFreeOne
    change some (intrinsicFreeCfg none (intrinsicFreeAt 6 answer)) = _
    congr 2
    funext port
    fin_cases port <;> rfl
  have run := intrinsicFreeThen (intrinsicFreeThen (intrinsicFreeThen (intrinsicFreeThen (intrinsicFreeThen
    (intrinsicFreeThen read enumerate) park) scan) frame) select) finish
  have initial : initList steinerUnaryForestIntrinsicFreeMachine raw = intrinsicFreeCfg (some .readCount) (intrinsicFreeAt 7 raw) := by
    apply congrArg (TM2.Cfg.mk (some IntrinsicFreeLabel.readCount) intrinsicFreeInitial)
    funext port
    fin_cases port <;> rfl
  change EvalsToInTime _ (initList steinerUnaryForestIntrinsicFreeMachine raw) _ _
  rw [initial]
  refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
  have input : raw.length = size+bits.length+1 := by
    simp only [raw,encodeSteinerUnaryForestIntrinsicFreeInput,List.length_append,List.length_cons,intrinsicFreeCount,
      encodeSteinerUnaryArcEnumerationInput,List.length_map,List.length_replicate,bits]
    omega
  have keyLength : keys.length = size^3+size^2 := by
    simp only [keys,intrinsicFreeKeys,List.length_map,steinerUnaryArcEnumerationAnswer_length]
  have taskLength : task.length = keys.length+3*bits.length+3 := by
    rw [shape]
    simp only [List.length_append,List.length_cons,intrinsicFreeZeros,List.length_replicate]
    omega
  have cubic := Nat.pow_le_pow_left (show size ≤ raw.length by omega) 3
  have square := Nat.pow_le_pow_left (show size ≤ raw.length by omega) 2
  change size+1+(2*size^3+5*size^2+6*size+3)+(keys.length+1)+(bits.length+1)+
    (3*bits.length+keys.length+4)+4*task.length+1 ≤ steinerUnaryForestIntrinsicFreeTime raw.length
  rw [steinerUnaryForestIntrinsicFreeTime]
  omega

/-- A single cubic polynomial works for every supplied counted forest size. -/
noncomputable def steinerUnaryForestIntrinsicFreeMachine_polytime :
    TM2ComputableInPolyTime
      (fun data : Σ n : ℕ, Arcs (Fin n) × ℕ => encodeSteinerUnaryForestIntrinsicFreeInput
        (steinerForestNetworkSize data.1 data.2.2) (steinerForestZeroPriceFlags (steinerForestOrderedCopiedWeights data.2.1 data.2.2)))
      id (fun data => steinerUnaryForestIntrinsicFreeAnswer data.2.1 data.2.2) where
  tm := steinerUnaryForestIntrinsicFreeMachine
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time := Polynomial.C 8*Polynomial.X^3+Polynomial.C 11*Polynomial.X^2+Polynomial.C 23*Polynomial.X+Polynomial.C 23
  outputsFun data := by
    simpa only [Equiv.refl,id_eq,List.map_id_fun,Polynomial.eval_mul,Polynomial.eval_add,Polynomial.eval_pow,Polynomial.eval_X,
      Polynomial.eval_C,steinerUnaryForestIntrinsicFreeTime] using steinerUnaryForestIntrinsicFreeMachine_run data.2.1 data.2.2

/-- The retained keys are a subsequence of the canonical pair stream. -/
theorem steinerUnaryForestIntrinsicFreeAnswer_length_le {n : ℕ} (G : Arcs (Fin n)) (h : ℕ) :
    let size := steinerForestNetworkSize n h
    (steinerUnaryForestIntrinsicFreeAnswer G h).length ≤ size^3+size^2 := by
  let size := steinerForestNetworkSize n h
  let keys := steinerAllArcQueries size
  have selected : (steinerForestIndexedIntrinsicFreeRows G h).Sublist keys := List.filter_sublist
  change (steinerUnaryForestIntrinsicFreeAnswer G h).length ≤ size^3+size^2
  rw [← steinerUnaryArcEnumerationAnswer_length size]
  simp only [steinerUnaryForestIntrinsicFreeAnswer,List.length_map,steinerUnaryArcEnumerationAnswer,
    encodeSteinerUnaryArcRows,encodeSteinerUnaryEndpointValues]
  exact (((selected.map steinerUnaryArcValues).flatMap _).flatMap _).length_le

end OnlineReachabilityPreservers
