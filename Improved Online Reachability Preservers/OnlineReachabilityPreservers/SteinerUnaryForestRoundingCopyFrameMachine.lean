import OnlineReachabilityPreservers.SteinerUnaryFactorProductMachine
import OnlineReachabilityPreservers.SteinerUnaryForestRoundingCopyEnumerationMachine
import OnlineReachabilityPreservers.SteinerUnaryForestRoundingDimensionsMachine

/-! Turn the graph's rounding counts into the live ordered list of original copied ranks. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev CopyFrameSymbol := SteinerUnaryCappedRowsSymbol
private def copyFrameBoundary : CopyFrameSymbol := Sum.inr none
private def copyFrameFactorBit (b : Bool) : CopyFrameSymbol := Sum.inr (some b)
private def copyFrameTally : CopyFrameSymbol := copyFrameFactorBit true
private abbrev copyFrameTallies (count : ℕ) : List CopyFrameSymbol := List.replicate count copyFrameTally

private def copyFrameHeader (vertices tiers trials : ℕ) : List CopyFrameSymbol :=
  copyFrameTallies vertices++copyFrameBoundary::(copyFrameTallies tiers++copyFrameBoundary::(copyFrameTallies trials++[copyFrameBoundary]))

/-- The three controls accompany the stream of copied ranks; each rank has its own delimiter. -/
def encodeSteinerUnaryForestRoundingCopyFrame (vertices tiers trials count : ℕ) : List SteinerUnaryCappedRowsSymbol :=
  copyFrameHeader vertices tiers trials++(steinerUnaryRoundingOrdinals count).map Sum.inr

/-- Multiply the number of roots and histories by the two directions, then enumerate. -/
def steinerUnaryForestRoundingCopyFrameAnswer (histories vertices tiers trials : ℕ) : List SteinerUnaryCappedRowsSymbol :=
  encodeSteinerUnaryForestRoundingCopyFrame vertices tiers trials (vertices*(2*histories))

private abbrev CopyFrameFactor := steinerUnaryFactorProductMachine
private abbrev CopyFrameOrdinal := steinerUnaryRoundingOrdinalMachine
private instance : Fintype CopyFrameFactor.Λ := CopyFrameFactor.ΛFin
private instance : Fintype CopyFrameFactor.σ := CopyFrameFactor.σFin
private instance : Fintype CopyFrameOrdinal.Λ := CopyFrameOrdinal.ΛFin
private instance : Fintype CopyFrameOrdinal.σ := CopyFrameOrdinal.σFin

private inductive CopyFrameLabel where
  | start | histories | vertices | saveTail | emitHeader
  | factor (label : CopyFrameFactor.Λ) | ordinal (label : CopyFrameOrdinal.Λ)
  deriving Fintype

private abbrev CopyFrameRegister := Option CopyFrameSymbol × CopyFrameFactor.σ × CopyFrameOrdinal.σ
private abbrev CopyFrameCode := StackMachineTag.Program (Fin 11) CopyFrameSymbol CopyFrameLabel CopyFrameRegister

private def copyFrameRegister (seen : Option CopyFrameSymbol) : CopyFrameRegister :=
  (seen,CopyFrameFactor.initialState,CopyFrameOrdinal.initialState)
private def copyFrameInitial := copyFrameRegister none
private def copyFrameFactorEntry : CopyFrameLabel := .factor CopyFrameFactor.main
private def copyFrameOrdinalEntry : CopyFrameLabel := .ordinal CopyFrameOrdinal.main

private def copyFrameFactorSlots : Fin 7 ↪ Fin 11 :=
  (Fin.castLEEmb (by decide)).trans (Equiv.swap (0 : Fin 11) 10).toEmbedding

private def copyFrameOrdinalSlots : Fin 3 ↪ Fin 11 where
  toFun := ![4,8,6]
  inj' := by intro a b equal; fin_cases a <;> fin_cases b <;> simp_all

private def copyFrameFactorTag : StackMachineTag Bool CopyFrameSymbol CopyFrameFactor.Λ CopyFrameLabel CopyFrameFactor.σ CopyFrameRegister where
  writeSymbol := copyFrameFactorBit
  readSymbol token := token.getRight?.join
  writeRegister r := (none,r,CopyFrameOrdinal.initialState)
  readRegister r := r.2.1
  writeLabel := .factor
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def copyFrameOrdinalTag : StackMachineTag (Option Bool) CopyFrameSymbol CopyFrameOrdinal.Λ CopyFrameLabel CopyFrameOrdinal.σ CopyFrameRegister where
  writeSymbol := Sum.inr
  readSymbol := Sum.getRight?
  writeRegister r := (none,CopyFrameFactor.initialState,r)
  readRegister r := r.2.2
  writeLabel := .ordinal
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def copyFrameMove (source destination : Fin 11) (apart : source ≠ destination) (insert : List CopyFrameSymbol)
    (again : CopyFrameLabel) (after : Option CopyFrameLabel) :
    StackPrefixMove (Fin 11) CopyFrameSymbol CopyFrameLabel CopyFrameRegister where
  source := source
  destination := destination
  apart := apart
  delimiter := none
  insert := insert
  again := again
  after := after
  initial := copyFrameInitial
  record := copyFrameRegister
  read := Prod.fst
  read_record _ := rfl

private def copyFrameSave := copyFrameMove 0 7 (by decide) [copyFrameBoundary] .saveTail (some copyFrameFactorEntry)
private def copyFrameEmit := copyFrameMove 7 8 (by decide) [] .emitHeader none

private def copyFrameNext (label : CopyFrameLabel) : CopyFrameCode := load (fun _ => copyFrameInitial) (goto fun _ => label)
private def copyFramePush (slot : Fin 11) (token : CopyFrameSymbol) (code : CopyFrameCode) : CopyFrameCode := push slot (fun _ => token) code

private def copyFrameProgram : CopyFrameLabel → CopyFrameCode
  | .start => copyFramePush 10 (copyFrameFactorBit false) (copyFramePush 10 copyFrameTally
      (copyFramePush 10 copyFrameTally (copyFramePush 10 (copyFrameFactorBit false) (copyFrameNext .histories))))
  | .histories => pop 0 (fun _ => copyFrameRegister) <| branch (fun r => decide (r.1 = some copyFrameTally))
      (copyFramePush 10 copyFrameTally (copyFrameNext .histories))
      (copyFramePush 10 (copyFrameFactorBit false) (copyFrameNext .vertices))
  | .vertices => pop 0 (fun _ => copyFrameRegister) <| branch (fun r => decide (r.1 = some copyFrameTally))
      (copyFramePush 10 copyFrameTally (copyFramePush 7 copyFrameTally (copyFrameNext .vertices)))
      (copyFramePush 7 copyFrameBoundary (copyFrameNext .saveTail))
  | .saveTail => copyFrameSave.code
  | .factor label => StackIndexEmbedding.statement copyFrameFactorSlots
      (copyFrameFactorTag.returningStatement copyFrameOrdinalEntry (CopyFrameFactor.m label))
  | .ordinal label => StackIndexEmbedding.statement copyFrameOrdinalSlots
      (copyFrameOrdinalTag.returningStatement .emitHeader (CopyFrameOrdinal.m label))
  | .emitHeader => copyFrameEmit.code

/-- The count multiplication feeds the ordinal machine directly, with the controls saved on another tape. -/
abbrev steinerUnaryForestRoundingCopyFrameMachine : FinTM2 where
  K := Fin 11
  k₀ := 0
  k₁ := 8
  Γ _ := CopyFrameSymbol
  Λ := CopyFrameLabel
  σ := CopyFrameRegister
  m := copyFrameProgram
  initialState := copyFrameInitial
  main := .start

private abbrev CopyFrameHost := steinerUnaryForestRoundingCopyFrameMachine

private def copyFrameTapes (fields : List (Fin 11 × List CopyFrameSymbol)) : Fin 11 → List CopyFrameSymbol :=
  fields.foldr (fun (slot,word) rest => Function.update rest slot word) (fun _ => [])

private def copyFrameCfg (label : Option CopyFrameLabel) (fields : List (Fin 11 × List CopyFrameSymbol)) : CopyFrameHost.Cfg :=
  ⟨label,copyFrameInitial,copyFrameTapes fields⟩

private abbrev CopyFrameRun (a b : CopyFrameHost.Cfg) (time : ℕ) := EvalsToInTime CopyFrameHost.step a (some b) time

private def copyFrameThen {a b c : CopyFrameHost.Cfg} {x y : ℕ}
    (first : CopyFrameRun a b x) (second : CopyFrameRun b c y) : CopyFrameRun a c (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ first second

private def copyFrameTick (label : CopyFrameLabel) (next : Option CopyFrameLabel) (a b : List (Fin 11 × List CopyFrameSymbol))
    (step : TM2.stepAux (copyFrameProgram label) copyFrameInitial (copyFrameTapes a) = copyFrameCfg next b) :
    CopyFrameRun (copyFrameCfg (some label) a) (copyFrameCfg next b) 1 := ⟨⟨1,congrArg some step⟩,le_rfl⟩

private def copyFrameTwo : List CopyFrameSymbol := [copyFrameFactorBit false,copyFrameTally,copyFrameTally,copyFrameFactorBit false]

private def copyFrameReadHistories (count used : ℕ) (tail : List CopyFrameSymbol) :
    CopyFrameRun (copyFrameCfg (some .histories) [(0,copyFrameTallies count++copyFrameBoundary::tail),(10,copyFrameTallies used++copyFrameTwo)])
      (copyFrameCfg (some .vertices) [(0,tail),(10,copyFrameFactorBit false::(copyFrameTallies (used+count)++copyFrameTwo))]) (count+1) := by
  induction count generalizing used with
  | zero =>
    refine copyFrameTick .histories _ _ _ ?_
    apply congrArg (TM2.Cfg.mk (some CopyFrameLabel.vertices) copyFrameInitial)
    funext slot
    fin_cases slot <;> rfl
  | succ count ih =>
    let rest := copyFrameTallies count++copyFrameBoundary::tail
    have tick : CopyFrameRun (copyFrameCfg (some .histories) [(0,copyFrameTally::rest),(10,copyFrameTallies used++copyFrameTwo)])
        (copyFrameCfg (some .histories) [(0,rest),(10,copyFrameTallies (used+1)++copyFrameTwo)]) 1 := by
      refine copyFrameTick .histories _ _ _ ?_
      apply congrArg (TM2.Cfg.mk (some CopyFrameLabel.histories) copyFrameInitial)
      funext slot
      fin_cases slot <;> rfl
    have run := copyFrameThen tick (ih (used+1))
    rw [show used+(count+1) = used+1+count by omega]
    exact ⟨run.toEvalsTo,run.steps_le_m.trans (by omega)⟩

private def copyFrameReadVertices (count used : ℕ) (tail factors : List CopyFrameSymbol) :
    CopyFrameRun (copyFrameCfg (some .vertices) [(0,copyFrameTallies count++copyFrameBoundary::tail),(7,copyFrameTallies used),
      (10,copyFrameTallies used++factors)])
      (copyFrameCfg (some .saveTail) [(0,tail),(7,copyFrameBoundary::copyFrameTallies (used+count)),
        (10,copyFrameTallies (used+count)++factors)]) (count+1) := by
  induction count generalizing used with
  | zero =>
    refine copyFrameTick .vertices _ _ _ ?_
    apply congrArg (TM2.Cfg.mk (some CopyFrameLabel.saveTail) copyFrameInitial)
    funext slot
    fin_cases slot <;> rfl
  | succ count ih =>
    let rest := copyFrameTallies count++copyFrameBoundary::tail
    have tick : CopyFrameRun (copyFrameCfg (some .vertices) [(0,copyFrameTally::rest),(7,copyFrameTallies used),(10,copyFrameTallies used++factors)])
        (copyFrameCfg (some .vertices) [(0,rest),(7,copyFrameTallies (used+1)),(10,copyFrameTallies (used+1)++factors)]) 1 := by
      refine copyFrameTick .vertices _ _ _ ?_
      apply congrArg (TM2.Cfg.mk (some CopyFrameLabel.vertices) copyFrameInitial)
      funext slot
      fin_cases slot <;> rfl
    have run := copyFrameThen tick (ih (used+1))
    rw [show used+(count+1) = used+1+count by omega]
    exact ⟨run.toEvalsTo,run.steps_le_m.trans (by omega)⟩

private def copyFrameTail (tiers trials : ℕ) : List CopyFrameSymbol :=
  copyFrameTallies tiers++copyFrameBoundary::copyFrameTallies trials

private def copyFrameFactorInput (histories vertices : ℕ) : List Bool := encodeSteinerUnaryFactorProduct [vertices,histories,2]

private theorem copyFrameFactorInput_shape (histories vertices : ℕ) :
    (copyFrameFactorInput histories vertices).map copyFrameFactorBit =
      copyFrameTallies vertices++copyFrameFactorBit false::(copyFrameTallies histories++copyFrameTwo) := by
  simp only [copyFrameFactorInput,encodeSteinerUnaryFactorProduct,List.flatMap_cons,List.flatMap_nil,List.map_append,List.map_cons,
    List.map_nil,List.append_nil,List.append_assoc,List.cons_append,List.nil_append]
  change (List.replicate vertices true).map copyFrameFactorBit++copyFrameFactorBit false::
    ((List.replicate histories true).map copyFrameFactorBit++copyFrameFactorBit false::
      ((List.replicate 2 true).map copyFrameFactorBit++[copyFrameFactorBit false])) = _
  rw [List.map_replicate,List.map_replicate,List.map_replicate]
  rfl

private theorem copyFrameHeader_shape (vertices tiers trials : ℕ) :
    (copyFrameHeader vertices tiers trials).reverse =
      copyFrameBoundary::(copyFrameTail tiers trials).reverse++copyFrameBoundary::copyFrameTallies vertices := by
  simp only [copyFrameHeader,copyFrameTail,copyFrameTallies,List.reverse_append,List.reverse_cons,List.reverse_replicate,
    List.append_assoc,List.cons_append,List.nil_append]
  rfl

private def copyFramePrepare (histories vertices tiers trials : ℕ) :
    let raw := encodeSteinerUnaryForestRoundingDimensions histories vertices tiers trials
    let factors := (copyFrameFactorInput histories vertices).map copyFrameFactorBit
    let header := copyFrameHeader vertices tiers trials
    CopyFrameRun (copyFrameCfg (some .start) [(0,raw)])
      (copyFrameCfg (some copyFrameFactorEntry) [(10,factors),(7,header.reverse)]) (raw.length+2) := by
  let raw := encodeSteinerUnaryForestRoundingDimensions histories vertices tiers trials
  let factors := (copyFrameFactorInput histories vertices).map copyFrameFactorBit
  let header := copyFrameHeader vertices tiers trials
  let tail := copyFrameTail tiers trials
  let rest := copyFrameTallies vertices++copyFrameBoundary::tail
  let unfactored := copyFrameFactorBit false::(copyFrameTallies histories++copyFrameTwo)
  let parsed : List (Fin 11 × List CopyFrameSymbol) := [(0,tail),(7,copyFrameBoundary::copyFrameTallies vertices),(10,factors)]
  have start : CopyFrameRun (copyFrameCfg (some .start) [(0,raw)]) (copyFrameCfg (some .histories) [(0,raw),(10,copyFrameTwo)]) 1 := by
    refine copyFrameTick .start _ _ _ ?_
    apply congrArg (TM2.Cfg.mk (some CopyFrameLabel.histories) copyFrameInitial)
    funext slot
    fin_cases slot <;> rfl
  have readHistories := copyFrameReadHistories histories 0 rest
  simp only [Nat.zero_add] at readHistories
  have readVertices := copyFrameReadVertices vertices 0 tail unfactored
  simp only [Nat.zero_add] at readVertices
  have emptyControl : copyFrameCfg (some .vertices) [(0,rest),(7,[]),(10,unfactored)] =
      copyFrameCfg (some .vertices) [(0,rest),(10,unfactored)] := by
    apply congrArg (TM2.Cfg.mk (some CopyFrameLabel.vertices) copyFrameInitial)
    funext slot
    fin_cases slot <;> rfl
  change CopyFrameRun (copyFrameCfg (some .vertices) [(0,rest),(7,[]),(10,unfactored)]) _ _ at readVertices
  rw [emptyControl] at readVertices
  have middle : CopyFrameRun (copyFrameCfg (some .vertices) [(0,rest),(10,unfactored)]) (copyFrameCfg (some .saveTail) parsed) (vertices+1) := by
    have factored : factors = copyFrameTallies vertices++unfactored := copyFrameFactorInput_shape _ _
    dsimp only [parsed]
    rw [factored]
    exact readVertices
  have save := copyFrameSave.runAll (host := copyFrameProgram) rfl tail (copyFrameTapes parsed) rfl rfl
  have archive : copyFrameSave.afterTapes tail [] (copyFrameTapes parsed) = copyFrameTapes [(10,factors),(7,header.reverse)] := by
    change Function.update (Function.update (copyFrameTapes parsed) 7 ([copyFrameBoundary]++tail.reverse++copyFrameBoundary::copyFrameTallies vertices)) 0 [] = _
    rw [show header.reverse = copyFrameBoundary::tail.reverse++copyFrameBoundary::copyFrameTallies vertices from copyFrameHeader_shape _ _ _]
    funext slot
    fin_cases slot <;> rfl
  rw [archive] at save
  have run := copyFrameThen (copyFrameThen (copyFrameThen start readHistories) middle) save
  have rawSize : raw.length = histories+vertices+tail.length+2 := by
    change (copyFrameTallies histories++copyFrameBoundary::(copyFrameTallies vertices++copyFrameBoundary::tail)).length = _
    simp only [copyFrameTallies,List.length_append,List.length_cons,List.length_replicate]
    omega
  refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
  change 1+(histories+1)+(vertices+1)+(tail.length+1) ≤ raw.length+2
  omega

private theorem copyFrameProductOutput (histories vertices : ℕ) :
    (steinerUnaryFactorProductAnswer [vertices,histories,2]).map copyFrameFactorBit =
      (encodeSteinerUnaryRoundingOrdinalCount (vertices*(2*histories))).map Sum.inr := by
  change (List.replicate ([vertices,histories,2] : List ℕ).prod true).map copyFrameFactorBit =
    (List.replicate (vertices*(2*histories)) (some true)).map Sum.inr
  simp only [List.map_replicate,List.prod_cons,List.prod_nil,Nat.mul_one]
  rw [Nat.mul_comm histories 2]
  rfl

private noncomputable def copyFrameRunFactor (histories vertices : ℕ) (header : List CopyFrameSymbol) :
    let raw := copyFrameFactorInput histories vertices
    let count := vertices*(2*histories)
    CopyFrameRun (copyFrameCfg (some copyFrameFactorEntry) [(10,raw.map copyFrameFactorBit),(7,header.reverse)])
      (copyFrameCfg (some copyFrameOrdinalEntry) [(4,(encodeSteinerUnaryRoundingOrdinalCount count).map Sum.inr),(7,header.reverse)])
      (steinerUnaryFactorProductTime 3 raw.length) := by
  let raw := copyFrameFactorInput histories vertices
  let out := steinerUnaryFactorProductAnswer [vertices,histories,2]
  let extra := copyFrameTapes [(7,header.reverse)]
  have spare (slot : Fin 7) : extra (copyFrameFactorSlots slot) = [] := by fin_cases slot <;> rfl
  have input := StackIndexEmbedding.mountedReturn_mappedSingleton copyFrameFactorSlots copyFrameFactorTag copyFrameOrdinalEntry extra spare
    (initList CopyFrameFactor raw) 0 raw copyFrameFactorEntry copyFrameInitial rfl rfl (fun _ => rfl)
  have output := StackIndexEmbedding.mountedReturn_mappedSingleton copyFrameFactorSlots copyFrameFactorTag copyFrameOrdinalEntry extra spare
    (haltList CopyFrameFactor out) 4 out copyFrameOrdinalEntry copyFrameInitial rfl rfl (fun _ => rfl)
  have child : TM2OutputsInTime CopyFrameFactor raw (some out) (steinerUnaryFactorProductTime 3 raw.length) :=
    steinerUnaryFactorProductMachine_run [vertices,histories,2]
  have run := StackIndexEmbedding.mountedReturn_run copyFrameFactorSlots copyFrameFactorTag copyFrameOrdinalEntry extra
    (base := CopyFrameFactor.m) (host := copyFrameProgram) (fun _ => rfl) child
  rw [input,output] at run
  change CopyFrameRun (copyFrameCfg (some copyFrameFactorEntry) [(10,raw.map copyFrameFactorBit),(7,header.reverse)])
    (copyFrameCfg (some copyFrameOrdinalEntry) [(4,out.map copyFrameFactorBit),(7,header.reverse)]) _ at run
  rw [copyFrameProductOutput] at run
  exact run

private noncomputable def copyFrameRunOrdinal (count : ℕ) (header : List CopyFrameSymbol) :
    let raw := encodeSteinerUnaryRoundingOrdinalCount count
    let out := steinerUnaryRoundingOrdinals count
    CopyFrameRun (copyFrameCfg (some copyFrameOrdinalEntry) [(4,raw.map Sum.inr),(7,header.reverse)])
      (copyFrameCfg (some .emitHeader) [(8,out.map Sum.inr),(7,header.reverse)]) (count^2+2*count+1) := by
  let raw := encodeSteinerUnaryRoundingOrdinalCount count
  let out := steinerUnaryRoundingOrdinals count
  let extra := copyFrameTapes [(7,header.reverse)]
  have spare (slot : Fin 3) : extra (copyFrameOrdinalSlots slot) = [] := by fin_cases slot <;> rfl
  have input := StackIndexEmbedding.mountedReturn_mappedSingleton copyFrameOrdinalSlots copyFrameOrdinalTag .emitHeader extra spare
    (initList CopyFrameOrdinal raw) 0 raw copyFrameOrdinalEntry copyFrameInitial rfl rfl (fun _ => rfl)
  have output := StackIndexEmbedding.mountedReturn_mappedSingleton copyFrameOrdinalSlots copyFrameOrdinalTag .emitHeader extra spare
    (haltList CopyFrameOrdinal out) 1 out .emitHeader copyFrameInitial rfl rfl (fun _ => rfl)
  have run := StackIndexEmbedding.mountedReturn_run copyFrameOrdinalSlots copyFrameOrdinalTag .emitHeader extra
    (base := CopyFrameOrdinal.m) (host := copyFrameProgram) (fun _ => rfl) (steinerUnaryRoundingOrdinalMachine_run count)
  rw [input,output] at run
  exact run

private def copyFrameRestore (header out : List CopyFrameSymbol) :
    CopyFrameRun (copyFrameCfg (some .emitHeader) [(8,out),(7,header.reverse)]) (copyFrameCfg none [(8,header++out)]) (header.length+1) := by
  let before := copyFrameTapes [(8,out),(7,header.reverse)]
  have run := copyFrameEmit.runAll (host := copyFrameProgram) rfl header.reverse before rfl rfl
  have shape : copyFrameEmit.afterTapes header.reverse [] before = copyFrameTapes [(8,header++out)] := by
    change Function.update (Function.update before 8 ([]++header.reverse.reverse++out)) 7 [] = _
    simp only [List.nil_append,List.reverse_reverse]
    funext slot
    fin_cases slot <;> rfl
  rw [shape,List.length_reverse] at run
  exact run

private theorem copyFrameSize (histories vertices tiers trials : ℕ) :
    (encodeSteinerUnaryForestRoundingDimensions histories vertices tiers trials).length = histories+vertices+tiers+trials+3 := by
  change (copyFrameTallies histories++copyFrameBoundary::(copyFrameTallies vertices++copyFrameBoundary::copyFrameTail tiers trials)).length = _
  simp only [copyFrameTail,copyFrameTallies,List.length_append,List.length_cons,List.length_replicate]
  omega

private theorem copyFrameProductSize (histories vertices : ℕ) : (copyFrameFactorInput histories vertices).length = histories+vertices+5 := by
  have shape := congrArg List.length (copyFrameFactorInput_shape histories vertices)
  simp only [List.length_map,copyFrameTwo,copyFrameTallies,List.length_append,List.length_cons,List.length_replicate,List.length_nil] at shape
  omega

private theorem copyFrameHeaderSize (vertices tiers trials : ℕ) : (copyFrameHeader vertices tiers trials).length = vertices+tiers+trials+3 := by
  simp only [copyFrameHeader,copyFrameTallies,List.length_append,List.length_cons,List.length_replicate,List.length_nil]
  omega

private theorem copyFrameCountBound (histories vertices tiers trials : ℕ) :
    vertices*(2*histories) ≤ 2*(encodeSteinerUnaryForestRoundingDimensions histories vertices tiers trials).length^2 := by
  let X := (encodeSteinerUnaryForestRoundingDimensions histories vertices tiers trials).length
  have size : X = histories+vertices+tiers+trials+3 := copyFrameSize _ _ _ _
  have product := Nat.mul_le_mul (show vertices ≤ X by omega) (show histories ≤ X by omega)
  change vertices*(2*histories) ≤ 2*X^2
  nlinarith only [product]

/-- The factor product and quadratic enumeration have a uniform polynomial clock in the unary header length. -/
def steinerUnaryForestRoundingCopyFrameTime (X : ℕ) : ℕ :=
  steinerUnaryFactorProductTime 3 (X+2)+(2*X^2+1)^2+2*X+3

/-- From the four original rounding counts, compute the copied rank stream and keep the three controls. -/
noncomputable def steinerUnaryForestRoundingCopyFrameMachine_run (histories vertices tiers trials : ℕ) :
    let raw := encodeSteinerUnaryForestRoundingDimensions histories vertices tiers trials
    TM2OutputsInTime steinerUnaryForestRoundingCopyFrameMachine raw
      (some (steinerUnaryForestRoundingCopyFrameAnswer histories vertices tiers trials)) (steinerUnaryForestRoundingCopyFrameTime raw.length) := by
  let raw := encodeSteinerUnaryForestRoundingDimensions histories vertices tiers trials
  let count := vertices*(2*histories)
  let header := copyFrameHeader vertices tiers trials
  let out := (steinerUnaryRoundingOrdinals count).map (Sum.inr : Option Bool → CopyFrameSymbol)
  have prepared := copyFramePrepare histories vertices tiers trials
  have factor := copyFrameRunFactor histories vertices header
  have listed := copyFrameRunOrdinal count header
  have restored := copyFrameRestore header out
  have run := copyFrameThen (copyFrameThen (copyFrameThen prepared factor) listed) restored
  have start : copyFrameCfg (some .start) [(0,raw)] = initList CopyFrameHost raw := by
    apply congrArg (TM2.Cfg.mk (some CopyFrameLabel.start) copyFrameInitial)
    funext slot
    fin_cases slot <;> rfl
  have finish : copyFrameCfg none [(8,steinerUnaryForestRoundingCopyFrameAnswer histories vertices tiers trials)] =
      haltList CopyFrameHost (steinerUnaryForestRoundingCopyFrameAnswer histories vertices tiers trials) := by
    apply congrArg (TM2.Cfg.mk none copyFrameInitial)
    funext slot
    fin_cases slot <;> rfl
  change CopyFrameRun (copyFrameCfg (some .start) [(0,raw)])
    (copyFrameCfg none [(8,steinerUnaryForestRoundingCopyFrameAnswer histories vertices tiers trials)]) _ at run
  rw [start,finish] at run
  have size : raw.length = histories+vertices+tiers+trials+3 := copyFrameSize _ _ _ _
  have factorSize := copyFrameProductSize histories vertices
  have factorBound := steinerUnaryFactorProductTime_mono 3 (show (copyFrameFactorInput histories vertices).length ≤ raw.length+2 by omega)
  have ordinalBound := Nat.pow_le_pow_left (Nat.add_le_add_right (copyFrameCountBound histories vertices tiers trials) 1) 2
  have ordinalForm : count^2+2*count+1 = (count+1)^2 := by ring
  have headerSize : header.length = vertices+tiers+trials+3 := copyFrameHeaderSize _ _ _
  refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
  change raw.length+2+steinerUnaryFactorProductTime 3 (copyFrameFactorInput histories vertices).length+(count^2+2*count+1)+
    (header.length+1) ≤ steinerUnaryForestRoundingCopyFrameTime raw.length
  rw [ordinalForm]
  dsimp only [steinerUnaryForestRoundingCopyFrameTime]
  change (count+1)^2 ≤ (2*raw.length^2+1)^2 at ordinalBound
  omega

/-- The enumeration from the actual graph header returns the original vertex ranks in their canonical order. -/
noncomputable def steinerUnaryForestRoundingCopyFrameMachine_run_graphCounts (h : ℕ) {n : ℕ} (graph : List (Fin n × Fin n)) :
    let raw := steinerUnaryForestRoundingDimensionsAnswer h graph
    TM2OutputsInTime steinerUnaryForestRoundingCopyFrameMachine raw
      (some (encodeSteinerUnaryForestRoundingCopyFrame n ((forestScale graph.toFinset h).log2+1) (earlyTrialCount (Fin n) h) (steinerForestRoundingCopyCount n h)))
      (steinerUnaryForestRoundingCopyFrameTime raw.length) :=
  steinerUnaryForestRoundingCopyFrameMachine_run (heightLexBlockCount n h) n ((forestScale graph.toFinset h).log2+1) (earlyTrialCount (Fin n) h)

noncomputable def steinerUnaryForestRoundingCopyFrameMachine_polytime :
    TM2ComputableInPolyTime (fun input : ℕ × ℕ × ℕ × ℕ => encodeSteinerUnaryForestRoundingDimensions input.1 input.2.1 input.2.2.1 input.2.2.2)
      id (fun input : ℕ × ℕ × ℕ × ℕ => steinerUnaryForestRoundingCopyFrameAnswer input.1 input.2.1 input.2.2.1 input.2.2.2) where
  tm := steinerUnaryForestRoundingCopyFrameMachine
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time :=
    let X : Polynomial ℕ := Polynomial.X
    (steinerUnaryFactorProductMachine_polytime 3).time.comp (X+Polynomial.C 2)+(Polynomial.C 2*X^2+Polynomial.C 1)^2+Polynomial.C 2*X+Polynomial.C 3
  outputsFun input := by
    simpa only [Equiv.refl,List.map_id_fun,id_eq,Polynomial.eval_comp,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,
      Polynomial.eval_C,Polynomial.eval_X,steinerUnaryFactorProductTime_eval,steinerUnaryForestRoundingCopyFrameTime] using
      steinerUnaryForestRoundingCopyFrameMachine_run input.1 input.2.1 input.2.2.1 input.2.2.2

/-- Keep at most the input header length plus the quadratic size of the copied-rank stream. -/
theorem steinerUnaryForestRoundingCopyFrameAnswer_length_le (histories vertices tiers trials : ℕ) :
    let X := (encodeSteinerUnaryForestRoundingDimensions histories vertices tiers trials).length
    (steinerUnaryForestRoundingCopyFrameAnswer histories vertices tiers trials).length ≤ X+(2*X^2+1)^2 := by
  let X := (encodeSteinerUnaryForestRoundingDimensions histories vertices tiers trials).length
  let C := vertices*(2*histories)
  let header := copyFrameHeader vertices tiers trials
  let out := steinerUnaryRoundingOrdinals C
  change (header++out.map (Sum.inr : Option Bool → CopyFrameSymbol)).length ≤ _
  simp only [List.length_append,List.length_map]
  have headerSize : header.length = vertices+tiers+trials+3 := copyFrameHeaderSize _ _ _
  have size : X = histories+vertices+tiers+trials+3 := copyFrameSize _ _ _ _
  have outSize : 2*out.length = C*(C+1) := steinerUnaryRoundingOrdinals_length C
  have polynomial : out.length ≤ (C+1)^2 := by nlinarith only [outSize]
  have fits : C+1 ≤ 2*X^2+1 := Nat.add_le_add_right (copyFrameCountBound histories vertices tiers trials) 1
  exact Nat.add_le_add (by omega) (polynomial.trans (Nat.pow_le_pow_left fits 2))

/-- The original graph fixes the controls and the ordered copied rank stream. -/
def steinerUnaryForestOriginalRoundingCopyFrameAnswer (h : ℕ) {n : ℕ} (graph : List (Fin n × Fin n)) : List SteinerUnaryCappedRowsSymbol :=
  encodeSteinerUnaryForestRoundingCopyFrame n ((forestScale graph.toFinset h).log2+1)
    (earlyTrialCount (Fin n) h) (steinerForestRoundingCopyCount n h)

private abbrev OriginalCopyFrameDimensions (h : ℕ) := steinerUnaryForestRoundingDimensionsMachine h
private abbrev OriginalCopyFrameDimensionLabel := (OriginalCopyFrameDimensions 0).Λ
private abbrev OriginalCopyFrameDimensionRegister := (OriginalCopyFrameDimensions 0).σ
private instance : Fintype OriginalCopyFrameDimensionLabel := (OriginalCopyFrameDimensions 0).ΛFin
private instance : Fintype OriginalCopyFrameDimensionRegister := (OriginalCopyFrameDimensions 0).σFin
private instance : Fintype CopyFrameHost.Λ := CopyFrameHost.ΛFin
private instance : Fintype CopyFrameHost.σ := CopyFrameHost.σFin

private inductive OriginalCopyFrameLabel where
  | dimensions (label : OriginalCopyFrameDimensionLabel) | enumerate (label : CopyFrameHost.Λ) | finish
  deriving Fintype

private abbrev OriginalCopyFrameRegister := OriginalCopyFrameDimensionRegister × CopyFrameHost.σ
private abbrev OriginalCopyFrameCode := StackMachineTag.Program (Fin 29) CopyFrameSymbol OriginalCopyFrameLabel OriginalCopyFrameRegister

private def originalCopyFrameInitial : OriginalCopyFrameRegister := ((OriginalCopyFrameDimensions 0).initialState,CopyFrameHost.initialState)
private def originalCopyFrameDimensionsEntry : OriginalCopyFrameLabel := .dimensions (OriginalCopyFrameDimensions 0).main
private def originalCopyFrameEnumEntry : OriginalCopyFrameLabel := .enumerate CopyFrameHost.main
private def originalCopyFrameDimensionSlots : Fin 29 ↪ Fin 29 := (Equiv.refl (Fin 29)).toEmbedding
private def originalCopyFrameEnumSlots : Fin 11 ↪ Fin 29 :=
  (Fin.castLEEmb (by decide)).trans (Equiv.swap (0 : Fin 29) 28).toEmbedding

private def originalCopyFrameDimensionTag : StackMachineTag CopyFrameSymbol CopyFrameSymbol OriginalCopyFrameDimensionLabel
    OriginalCopyFrameLabel OriginalCopyFrameDimensionRegister OriginalCopyFrameRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister r := (r,CopyFrameHost.initialState)
  readRegister := Prod.fst
  writeLabel := .dimensions
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def originalCopyFrameEnumTag : StackMachineTag CopyFrameSymbol CopyFrameSymbol CopyFrameHost.Λ
    OriginalCopyFrameLabel CopyFrameHost.σ OriginalCopyFrameRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister r := ((OriginalCopyFrameDimensions 0).initialState,r)
  readRegister := Prod.snd
  writeLabel := .enumerate
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def originalCopyFrameProgram (h : ℕ) : OriginalCopyFrameLabel → OriginalCopyFrameCode
  | .dimensions label => StackIndexEmbedding.statement originalCopyFrameDimensionSlots
      (originalCopyFrameDimensionTag.returningStatement originalCopyFrameEnumEntry ((OriginalCopyFrameDimensions h).m label))
  | .enumerate label => StackIndexEmbedding.statement originalCopyFrameEnumSlots
      (originalCopyFrameEnumTag.returningStatement .finish (CopyFrameHost.m label))
  | .finish => load (fun _ => originalCopyFrameInitial) halt

/-- Read the original graph, derive its rounding counts and emit the ordered copied rank stream. -/
abbrev steinerUnaryForestOriginalRoundingCopyFrameMachine (h : ℕ) : FinTM2 where
  K := Fin 29
  k₀ := 5
  k₁ := 8
  Γ _ := CopyFrameSymbol
  Λ := OriginalCopyFrameLabel
  σ := OriginalCopyFrameRegister
  m := originalCopyFrameProgram h
  initialState := originalCopyFrameInitial
  main := originalCopyFrameDimensionsEntry

private def originalCopyFrameEmpty : Fin 29 → List CopyFrameSymbol := fun _ => []
private def originalCopyFrameCfg (h : ℕ) (label : Option OriginalCopyFrameLabel) (port : Fin 29) (word : List CopyFrameSymbol) :
    (steinerUnaryForestOriginalRoundingCopyFrameMachine h).Cfg :=
  ⟨label,originalCopyFrameInitial,Function.update originalCopyFrameEmpty port word⟩

private abbrev OriginalCopyFrameRun {h : ℕ} (a b : (steinerUnaryForestOriginalRoundingCopyFrameMachine h).Cfg) (time : ℕ) :=
  EvalsToInTime (steinerUnaryForestOriginalRoundingCopyFrameMachine h).step a (some b) time

private def originalCopyFrameThen {h : ℕ} {a b c : (steinerUnaryForestOriginalRoundingCopyFrameMachine h).Cfg} {x y : ℕ}
    (first : OriginalCopyFrameRun (h := h) a b x) (second : OriginalCopyFrameRun (h := h) b c y) : OriginalCopyFrameRun (h := h) a c (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ first second

private noncomputable def originalCopyFrameRunDimensions (h : ℕ) {n : ℕ} (graph : List (Fin n × Fin n)) :
    let raw := encodeSteinerUnaryGraphHopCodes graph
    let header := steinerUnaryForestRoundingDimensionsAnswer h graph
    OriginalCopyFrameRun (h := h) (originalCopyFrameCfg h (some originalCopyFrameDimensionsEntry) 5 raw)
      (originalCopyFrameCfg h (some originalCopyFrameEnumEntry) 28 header) ((steinerUnaryForestRoundingDimensionsClock h).eval raw.length) := by
  let raw := encodeSteinerUnaryGraphHopCodes graph
  let header := steinerUnaryForestRoundingDimensionsAnswer h graph
  have vacant (slot : Fin 29) : originalCopyFrameEmpty (originalCopyFrameDimensionSlots slot) = [] := rfl
  have input := StackIndexEmbedding.mountedReturn_singleton originalCopyFrameDimensionSlots originalCopyFrameDimensionTag originalCopyFrameEnumEntry
    originalCopyFrameEmpty vacant rfl (initList (OriginalCopyFrameDimensions h) raw) 5 raw originalCopyFrameDimensionsEntry originalCopyFrameInitial rfl rfl (fun _ => rfl)
  have output := StackIndexEmbedding.mountedReturn_singleton originalCopyFrameDimensionSlots originalCopyFrameDimensionTag originalCopyFrameEnumEntry
    originalCopyFrameEmpty vacant rfl (haltList (OriginalCopyFrameDimensions h) header) 28 header originalCopyFrameEnumEntry originalCopyFrameInitial rfl rfl (fun _ => rfl)
  have run := StackIndexEmbedding.mountedReturn_run originalCopyFrameDimensionSlots originalCopyFrameDimensionTag originalCopyFrameEnumEntry originalCopyFrameEmpty
    (base := (OriginalCopyFrameDimensions h).m) (host := originalCopyFrameProgram h) (fun _ => rfl) (steinerUnaryForestRoundingDimensionsMachine_run h graph)
  rw [input,output] at run
  exact run

private noncomputable def originalCopyFrameRunEnumeration (h : ℕ) {n : ℕ} (graph : List (Fin n × Fin n)) :
    let header := steinerUnaryForestRoundingDimensionsAnswer h graph
    let out := steinerUnaryForestOriginalRoundingCopyFrameAnswer h graph
    OriginalCopyFrameRun (h := h) (originalCopyFrameCfg h (some originalCopyFrameEnumEntry) 28 header)
      (originalCopyFrameCfg h (some .finish) 8 out) (steinerUnaryForestRoundingCopyFrameTime header.length) := by
  let header := steinerUnaryForestRoundingDimensionsAnswer h graph
  let out := steinerUnaryForestOriginalRoundingCopyFrameAnswer h graph
  have vacant (slot : Fin 11) : originalCopyFrameEmpty (originalCopyFrameEnumSlots slot) = [] := rfl
  have input := StackIndexEmbedding.mountedReturn_singleton originalCopyFrameEnumSlots originalCopyFrameEnumTag .finish
    originalCopyFrameEmpty vacant rfl (initList CopyFrameHost header) 0 header originalCopyFrameEnumEntry originalCopyFrameInitial rfl rfl (fun _ => rfl)
  have output := StackIndexEmbedding.mountedReturn_singleton originalCopyFrameEnumSlots originalCopyFrameEnumTag .finish
    originalCopyFrameEmpty vacant rfl (haltList CopyFrameHost out) 8 out .finish originalCopyFrameInitial rfl rfl (fun _ => rfl)
  have child : TM2OutputsInTime CopyFrameHost header (some out) (steinerUnaryForestRoundingCopyFrameTime header.length) :=
    steinerUnaryForestRoundingCopyFrameMachine_run_graphCounts h graph
  have run := StackIndexEmbedding.mountedReturn_run originalCopyFrameEnumSlots originalCopyFrameEnumTag .finish originalCopyFrameEmpty
    (base := CopyFrameHost.m) (host := originalCopyFrameProgram h) (fun _ => rfl) child
  rw [input,output] at run
  exact run

private noncomputable abbrev copyFramePolynomial := steinerUnaryForestRoundingCopyFrameMachine_polytime.time

private theorem copyFramePolynomial_eval (X : ℕ) : copyFramePolynomial.eval X = steinerUnaryForestRoundingCopyFrameTime X := by
  simp only [copyFramePolynomial,steinerUnaryForestRoundingCopyFrameMachine_polytime,Polynomial.eval_comp,Polynomial.eval_add,
    Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_C,Polynomial.eval_X,steinerUnaryFactorProductTime_eval,steinerUnaryForestRoundingCopyFrameTime]

private theorem copyFrameTime_mono : Monotone steinerUnaryForestRoundingCopyFrameTime := by
  intro a b smaller
  dsimp only [steinerUnaryForestRoundingCopyFrameTime]
  gcongr
  exact steinerUnaryFactorProductTime_mono 3 (Nat.add_le_add_right smaller 2)

/-- The clock is polynomial in the original graph input length at fixed height. -/
noncomputable def steinerUnaryForestOriginalRoundingCopyFrameClock (h : ℕ) : Polynomial ℕ :=
  steinerUnaryForestRoundingDimensionsClock h+copyFramePolynomial.comp (steinerUnaryForestRoundingDimensionsFrame h)+Polynomial.C 1

noncomputable def steinerUnaryForestOriginalRoundingCopyFrameMachine_run (h : ℕ) {n : ℕ} (graph : List (Fin n × Fin n)) :
    let raw := encodeSteinerUnaryGraphHopCodes graph
    TM2OutputsInTime (steinerUnaryForestOriginalRoundingCopyFrameMachine h) raw
      (some (steinerUnaryForestOriginalRoundingCopyFrameAnswer h graph)) ((steinerUnaryForestOriginalRoundingCopyFrameClock h).eval raw.length) := by
  let raw := encodeSteinerUnaryGraphHopCodes graph
  let out := steinerUnaryForestOriginalRoundingCopyFrameAnswer h graph
  let header := steinerUnaryForestRoundingDimensionsAnswer h graph
  let host := steinerUnaryForestOriginalRoundingCopyFrameMachine h
  have dimensions := originalCopyFrameRunDimensions h graph
  have listed := originalCopyFrameRunEnumeration h graph
  have finish : OriginalCopyFrameRun (h := h) (originalCopyFrameCfg h (some .finish) 8 out) (originalCopyFrameCfg h none 8 out) 1 :=
    ⟨⟨1,rfl⟩,le_rfl⟩
  have run := originalCopyFrameThen (originalCopyFrameThen dimensions listed) finish
  have input : originalCopyFrameCfg h (some originalCopyFrameDimensionsEntry) 5 raw = initList host raw := by
    apply congrArg (TM2.Cfg.mk (some originalCopyFrameDimensionsEntry) originalCopyFrameInitial)
    funext slot
    fin_cases slot <;> rfl
  have output : originalCopyFrameCfg h none 8 out = haltList host out := by
    apply congrArg (TM2.Cfg.mk none originalCopyFrameInitial)
    funext slot
    fin_cases slot <;> rfl
  change OriginalCopyFrameRun (h := h) (originalCopyFrameCfg h (some originalCopyFrameDimensionsEntry) 5 raw) (originalCopyFrameCfg h none 8 out) _ at run
  rw [input,output] at run
  have bound : header.length ≤ (steinerUnaryForestRoundingDimensionsFrame h).eval raw.length := steinerUnaryForestRoundingDimensionsAnswer_length_le h graph
  refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
  change (steinerUnaryForestRoundingDimensionsClock h).eval raw.length+steinerUnaryForestRoundingCopyFrameTime header.length+1 ≤
    (steinerUnaryForestOriginalRoundingCopyFrameClock h).eval raw.length
  simp only [steinerUnaryForestOriginalRoundingCopyFrameClock,Polynomial.eval_add,Polynomial.eval_comp,Polynomial.eval_C,copyFramePolynomial_eval]
  exact Nat.add_le_add_right (Nat.add_le_add_left (copyFrameTime_mono bound) _) _

noncomputable def steinerUnaryForestOriginalRoundingCopyFrameMachine_polytime (h : ℕ) :
    TM2ComputableInPolyTime (fun input : Σ n : ℕ, List (Fin n × Fin n) => encodeSteinerUnaryGraphHopCodes input.2)
      id (fun input => steinerUnaryForestOriginalRoundingCopyFrameAnswer h input.2) where
  tm := steinerUnaryForestOriginalRoundingCopyFrameMachine h
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time := steinerUnaryForestOriginalRoundingCopyFrameClock h
  outputsFun input := by
    simpa only [Equiv.refl,id_eq,List.map_id_fun] using steinerUnaryForestOriginalRoundingCopyFrameMachine_run h input.2

/-- A fixed-height graph has a polynomial-size copied rank frame. -/
noncomputable def steinerUnaryForestOriginalRoundingCopyFrameSize (h : ℕ) : Polynomial ℕ :=
  let H := steinerUnaryForestRoundingDimensionsFrame h
  H+(Polynomial.C 2*H^2+Polynomial.C 1)^2

theorem steinerUnaryForestOriginalRoundingCopyFrameAnswer_length_le (h : ℕ) {n : ℕ} (graph : List (Fin n × Fin n)) :
    (steinerUnaryForestOriginalRoundingCopyFrameAnswer h graph).length ≤
      (steinerUnaryForestOriginalRoundingCopyFrameSize h).eval (encodeSteinerUnaryGraphHopCodes graph).length := by
  let header := steinerUnaryForestRoundingDimensionsAnswer h graph
  have bound : header.length ≤ (steinerUnaryForestRoundingDimensionsFrame h).eval (encodeSteinerUnaryGraphHopCodes graph).length :=
    steinerUnaryForestRoundingDimensionsAnswer_length_le h graph
  have size : (steinerUnaryForestOriginalRoundingCopyFrameAnswer h graph).length ≤ header.length+(2*header.length^2+1)^2 :=
    steinerUnaryForestRoundingCopyFrameAnswer_length_le (heightLexBlockCount n h) n ((forestScale graph.toFinset h).log2+1) (earlyTrialCount (Fin n) h)
  refine size.trans ?_
  simp only [steinerUnaryForestOriginalRoundingCopyFrameSize,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_C]
  gcongr

end OnlineReachabilityPreservers
