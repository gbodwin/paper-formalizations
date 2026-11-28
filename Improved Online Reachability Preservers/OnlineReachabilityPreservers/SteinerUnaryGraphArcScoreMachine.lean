import OnlineReachabilityPreservers.SteinerUnaryDecreasingArcMachine
import OnlineReachabilityPreservers.SteinerUnaryGraphHopLookupMachine

/-! Make one ordered arc record from the graph and the exact native
distance of its destination to a specified target. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev ArcScoreSymbol := SteinerGraphSeedStartSymbol
private abbrev ArcScoreLookup := steinerUnaryGraphHopLookupMachine
private instance : Fintype ArcScoreLookup.Λ := ArcScoreLookup.ΛFin
private instance : Fintype ArcScoreLookup.σ := ArcScoreLookup.σFin

private inductive ArcScoreField where
  | target | source | destination
  deriving DecidableEq

private instance : Fintype ArcScoreField where
  elems := {.target,.source,.destination}
  complete := by intro field; cases field <;> simp

private inductive ArcScoreMove where
  | feedDestination | feedTarget | archiveScore | restoreScore | restoreEndpoints
  deriving DecidableEq

private instance : Fintype ArcScoreMove where
  elems := {.feedDestination,.feedTarget,.archiveScore,.restoreScore,.restoreEndpoints}
  complete := by intro move; cases move <;> simp

private inductive ArcScoreLabel where
  | scan (field : ArcScoreField)
  | move (part : ArcScoreMove)
  | lookup (label : ArcScoreLookup.Λ)
  deriving Fintype

private abbrev ArcScoreRegister := Option ArcScoreSymbol × ArcScoreLookup.σ
private abbrev ArcScoreCode := StackMachineTag.Program (Fin 22) ArcScoreSymbol ArcScoreLabel ArcScoreRegister

private def arcScoreInitial : ArcScoreRegister := (none,ArcScoreLookup.initialState)
private def arcScoreTally : ArcScoreSymbol := steinerGraphSeedWordSymbol (some true)
private def arcScoreFieldEnd : ArcScoreSymbol := steinerGraphSeedWordSymbol none
private def arcScoreRowEnd : ArcScoreSymbol := Sum.inr (Sum.inr (Sum.inl false))
private abbrev arcScoreTallies (x : ℕ) := List.replicate x arcScoreTally

private def arcScoreGraphSymbol (s : SteinerUnaryCappedRowsSymbol) : ArcScoreSymbol := Sum.inr (Sum.inr s)
private def arcScoreReadGraph : ArcScoreSymbol → Option SteinerUnaryCappedRowsSymbol
  | Sum.inr (Sum.inr s) => some s
  | _ => none

private def arcScoreNext (label : ArcScoreLabel) : ArcScoreCode :=
  load (fun _ => arcScoreInitial) (goto fun _ => label)
private def arcScoreStop : ArcScoreCode := load (fun _ => arcScoreInitial) halt
private def arcScorePop (slot : Fin 22) (rest : ArcScoreCode) : ArcScoreCode :=
  pop slot (fun _ symbol => (symbol,ArcScoreLookup.initialState)) rest
private def arcScoreKeep (slot : Fin 22) (rest : ArcScoreCode) : ArcScoreCode :=
  push slot (fun r => r.1.getD arcScoreFieldEnd) rest

private def arcScoreNextField : ArcScoreField → ArcScoreLabel
  | .target => .scan .source
  | .source => .scan .destination
  | .destination => .move .feedDestination

private def arcScoreKeepField (field : ArcScoreField) (rest : ArcScoreCode) : ArcScoreCode :=
  match field with
  | .target => arcScoreKeep 18 rest
  | .source => arcScoreKeep 20 rest
  | .destination => arcScoreKeep 19 (arcScoreKeep 20 rest)

private def arcScoreMoveFrom : ArcScoreMove → Fin 22
  | .feedDestination => 19
  | .feedTarget => 18
  | .archiveScore => 3
  | .restoreScore => 21
  | .restoreEndpoints => 20

private def arcScoreMoveTo : ArcScoreMove → Fin 22
  | .feedDestination | .feedTarget => 5
  | .archiveScore => 21
  | .restoreScore | .restoreEndpoints => 3

private def arcScoreStart : ArcScoreLabel := .lookup ArcScoreLookup.main

private def arcScoreMoveAfter : ArcScoreMove → ArcScoreCode
  | .feedDestination => arcScoreNext (.move .feedTarget)
  | .feedTarget => arcScoreNext arcScoreStart
  | .archiveScore => push 3 (fun _ => arcScoreRowEnd) (arcScoreNext (.move .restoreScore))
  | .restoreScore => arcScoreNext (.move .restoreEndpoints)
  | .restoreEndpoints => arcScoreStop

private def arcScoreLookupTag :
    StackMachineTag SteinerUnaryCappedRowsSymbol ArcScoreSymbol ArcScoreLookup.Λ ArcScoreLabel
      ArcScoreLookup.σ ArcScoreRegister where
  writeSymbol := arcScoreGraphSymbol
  readSymbol := arcScoreReadGraph
  writeRegister r := (none,r)
  readRegister := Prod.snd
  writeLabel := .lookup
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def arcScoreLookupSlots : Fin 18 ↪ Fin 22 where
  toFun i := ⟨i.val,i.isLt.trans (by decide)⟩
  inj' := fun _ _ same => Fin.ext (congrArg (Fin.val : Fin 22 → ℕ) same)

private def arcScoreLookupCode : ArcScoreLabel → StackMachineTag.Program (Fin 18)
    ArcScoreSymbol ArcScoreLabel ArcScoreRegister
  | .lookup label => arcScoreLookupTag.returningStatement (.move .archiveScore) (ArcScoreLookup.m label)
  | _ => halt

private def arcScoreProgram : ArcScoreLabel → ArcScoreCode
  | .scan field => arcScorePop 5 <| arcScoreKeepField field <|
      branch (fun r => decide (r.1 = some arcScoreFieldEnd))
        (arcScoreNext (arcScoreNextField field)) (arcScoreNext (.scan field))
  | .move part => arcScorePop (arcScoreMoveFrom part) <| branch (fun r => r.1.isSome)
      (arcScoreKeep (arcScoreMoveTo part) (arcScoreNext (.move part))) (arcScoreMoveAfter part)
  | .lookup label => StackIndexEmbedding.statement arcScoreLookupSlots (arcScoreLookupCode (.lookup label))

/-- Compute a destination's exact hop score and return it alongside the
original arc endpoints in the ordered paired-row format. -/
abbrev steinerUnaryGraphArcScoreMachine : FinTM2 where
  K := Fin 22
  k₀ := 5
  k₁ := 3
  Γ _ := ArcScoreSymbol
  Λ := ArcScoreLabel
  main := .scan .target
  σ := ArcScoreRegister
  initialState := arcScoreInitial
  m := arcScoreProgram

private def arcScoreTapes (live answer target destination endpoints distance : List ArcScoreSymbol) (i : Fin 22) :
    List ArcScoreSymbol :=
  if i = 5 then live else if i = 3 then answer else if i = 18 then target
  else if i = 19 then destination else if i = 20 then endpoints else if i = 21 then distance else []

private def arcScoreCfg (label : Option ArcScoreLabel) (live answer target destination endpoints distance : List ArcScoreSymbol) :
    steinerUnaryGraphArcScoreMachine.Cfg :=
  ⟨label,arcScoreInitial,arcScoreTapes live answer target destination endpoints distance⟩

private abbrev ArcScoreRun (a b : steinerUnaryGraphArcScoreMachine.Cfg) (time : ℕ) :=
  EvalsToInTime steinerUnaryGraphArcScoreMachine.step a (some b) time

private def arcScoreOne {a b : steinerUnaryGraphArcScoreMachine.Cfg}
    (move : steinerUnaryGraphArcScoreMachine.step a = some b) : ArcScoreRun a b 1 := ⟨⟨1,move⟩,le_rfl⟩

private def arcScoreThen {a b c : steinerUnaryGraphArcScoreMachine.Cfg} {x y : ℕ}
    (first : ArcScoreRun a b x) (second : ArcScoreRun b c y) : ArcScoreRun a c (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ first second

/-- Keep one original graph frame with the target and both endpoints. -/
def encodeSteinerUnaryGraphArcScore {n : ℕ} (rows : List (Fin n × Fin n)) (arc : Fin n × Fin n) (target : Fin n) :
    List ArcScoreSymbol :=
  (encodeSteinerUnaryRoundPriorVector [target.val,arc.1.val,arc.2.val]++encodeSteinerUnaryGraphHopCodes rows).map
    arcScoreGraphSymbol

/-- A one-record instance of the distance-decorated ordered arc table. -/
def steinerUnaryGraphArcScoreAnswer {n : ℕ} (rows : List (Fin n × Fin n)) (arc : Fin n × Fin n) (target : Fin n) :
    List ArcScoreSymbol :=
  encodeSteinerUnaryArcSeedPairedRows (steinerUnaryDecreasingArcRows rows.toFinset [arc] target)

private theorem arcScoreUpdate5 (live answer target destination endpoints distance next : List ArcScoreSymbol) :
    Function.update (arcScoreTapes live answer target destination endpoints distance) 5 next = arcScoreTapes next answer target destination endpoints distance := by
  funext i
  by_cases equal : i = 5
  · subst i; simp [arcScoreTapes]
  · simp [arcScoreTapes,equal]

private theorem arcScoreUpdate3 (live answer target destination endpoints distance next : List ArcScoreSymbol) :
    Function.update (arcScoreTapes live answer target destination endpoints distance) 3 next = arcScoreTapes live next target destination endpoints distance := by
  funext i
  by_cases equal : i = 3
  · subst i; simp [arcScoreTapes]
  · simp [arcScoreTapes,equal]

private theorem arcScoreUpdate18 (live answer target destination endpoints distance next : List ArcScoreSymbol) :
    Function.update (arcScoreTapes live answer target destination endpoints distance) 18 next = arcScoreTapes live answer next destination endpoints distance := by
  funext i
  by_cases equal : i = 18
  · subst i; simp [arcScoreTapes]
  · simp [arcScoreTapes,equal]

private theorem arcScoreUpdate19 (live answer target destination endpoints distance next : List ArcScoreSymbol) :
    Function.update (arcScoreTapes live answer target destination endpoints distance) 19 next = arcScoreTapes live answer target next endpoints distance := by
  funext i
  by_cases equal : i = 19
  · subst i; simp [arcScoreTapes]
  · simp [arcScoreTapes,equal]

private theorem arcScoreUpdate20 (live answer target destination endpoints distance next : List ArcScoreSymbol) :
    Function.update (arcScoreTapes live answer target destination endpoints distance) 20 next = arcScoreTapes live answer target destination next distance := by
  funext i
  by_cases equal : i = 20
  · subst i; simp [arcScoreTapes]
  · simp [arcScoreTapes,equal]

private theorem arcScoreUpdate21 (live answer target destination endpoints distance next : List ArcScoreSymbol) :
    Function.update (arcScoreTapes live answer target destination endpoints distance) 21 next = arcScoreTapes live answer target destination endpoints next := by
  funext i
  by_cases equal : i = 21
  · subst i; simp [arcScoreTapes]
  · simp [arcScoreTapes,equal]

private def arcScoreSaveCfg (field : ArcScoreField) (label : ArcScoreLabel)
    (live target destination endpoints copied : List ArcScoreSymbol) : steinerUnaryGraphArcScoreMachine.Cfg :=
  match field with
  | .target => arcScoreCfg (some label) live [] (copied++target) destination endpoints []
  | .source => arcScoreCfg (some label) live [] target destination (copied++endpoints) []
  | .destination => arcScoreCfg (some label) live [] target (copied++destination) (copied++endpoints) []

private def arcScoreScanSymbol (last : Bool) : ArcScoreSymbol :=
  if last then arcScoreFieldEnd else arcScoreTally

private def arcScoreScanNext (field : ArcScoreField) (last : Bool) : ArcScoreLabel :=
  if last then arcScoreNextField field else .scan field

private theorem arcScoreScanOnce (field : ArcScoreField) (last : Bool)
    (word target destination endpoints copied : List ArcScoreSymbol) :
    let symbol := arcScoreScanSymbol last
    steinerUnaryGraphArcScoreMachine.step
      (arcScoreSaveCfg field (.scan field) (symbol::word) target destination endpoints copied) =
      some (arcScoreSaveCfg field (arcScoreScanNext field last) word target destination endpoints (symbol::copied)) := by
  let symbol := arcScoreScanSymbol last
  have chosen : decide (some symbol = some arcScoreFieldEnd) = last := by cases last <;> rfl
  cases field with
  | target =>
    change some (TM2.stepAux (branch (fun r : ArcScoreRegister => decide (r.1 = some arcScoreFieldEnd))
        (arcScoreNext (arcScoreNextField .target)) (arcScoreNext (.scan .target)))
      (some symbol,ArcScoreLookup.initialState)
      (Function.update (Function.update (arcScoreTapes (symbol::word) [] (copied++target) destination endpoints [])
        5 word) 18 (symbol::(copied++target)))) = _
    rw [arcScoreUpdate5,arcScoreUpdate18]
    simp only [TM2.stepAux,chosen,arcScoreScanNext,arcScoreSaveCfg,arcScoreCfg,List.cons_append,arcScoreNext]
    cases last <;> rfl
  | source =>
    change some (TM2.stepAux (branch (fun r : ArcScoreRegister => decide (r.1 = some arcScoreFieldEnd))
        (arcScoreNext (arcScoreNextField .source)) (arcScoreNext (.scan .source)))
      (some symbol,ArcScoreLookup.initialState)
      (Function.update (Function.update (arcScoreTapes (symbol::word) [] target destination (copied++endpoints) [])
        5 word) 20 (symbol::(copied++endpoints)))) = _
    rw [arcScoreUpdate5,arcScoreUpdate20]
    simp only [TM2.stepAux,chosen,arcScoreScanNext,arcScoreSaveCfg,arcScoreCfg,List.cons_append,arcScoreNext]
    cases last <;> rfl
  | destination =>
    change some (TM2.stepAux (branch (fun r : ArcScoreRegister => decide (r.1 = some arcScoreFieldEnd))
        (arcScoreNext (arcScoreNextField .destination)) (arcScoreNext (.scan .destination)))
      (some symbol,ArcScoreLookup.initialState)
      (Function.update (Function.update (Function.update
        (arcScoreTapes (symbol::word) [] target (copied++destination) (copied++endpoints) []) 5 word)
        19 (symbol::(copied++destination))) 20 (symbol::(copied++endpoints)))) = _
    rw [arcScoreUpdate5,arcScoreUpdate19,arcScoreUpdate20]
    simp only [TM2.stepAux,chosen,arcScoreScanNext,arcScoreSaveCfg,arcScoreCfg,List.cons_append,arcScoreNext]
    cases last <;> rfl

private def arcScoreScan (field : ArcScoreField) (count : ℕ) (word target destination endpoints copied : List ArcScoreSymbol) :
    ArcScoreRun (arcScoreSaveCfg field (.scan field) (arcScoreTallies count++arcScoreFieldEnd::word)
        target destination endpoints copied)
      (arcScoreSaveCfg field (arcScoreNextField field) word target destination endpoints
        (arcScoreFieldEnd::(arcScoreTallies count++copied))) (count+1) := by
  induction count generalizing copied with
  | zero => exact arcScoreOne (arcScoreScanOnce field true word target destination endpoints copied)
  | succ count ih =>
    have first := arcScoreOne (arcScoreScanOnce field false (arcScoreTallies count++arcScoreFieldEnd::word)
      target destination endpoints copied)
    have all := arcScoreThen first (ih (arcScoreTally::copied))
    have joined : arcScoreTallies count++arcScoreTally::copied = arcScoreTallies (count+1)++copied := by
      simp only [arcScoreTallies,List.replicate_succ',List.append_assoc,List.singleton_append]
    change ArcScoreRun _ (arcScoreSaveCfg field (arcScoreNextField field) word target destination endpoints
      (arcScoreFieldEnd::(arcScoreTallies count++arcScoreTally::copied))) _ at all
    rw [joined] at all
    simpa [arcScoreScanSymbol,List.replicate_succ,List.cons_append,Nat.add_comm] using all

private def arcScoreMoveCfg (part : ArcScoreMove) (source dest target endpoints : List ArcScoreSymbol) :
    steinerUnaryGraphArcScoreMachine.Cfg :=
  match part with
  | .feedDestination => arcScoreCfg (some (.move part)) dest [] target source endpoints []
  | .feedTarget => arcScoreCfg (some (.move part)) dest [] source [] endpoints []
  | .archiveScore => arcScoreCfg (some (.move part)) [] source [] [] endpoints dest
  | .restoreScore => arcScoreCfg (some (.move part)) [] dest [] [] endpoints source
  | .restoreEndpoints => arcScoreCfg (some (.move part)) [] dest [] [] source []

private def arcScoreMoveDone (part : ArcScoreMove) (dest target endpoints : List ArcScoreSymbol) :
    steinerUnaryGraphArcScoreMachine.Cfg :=
  match part with
  | .feedDestination => arcScoreCfg (some (.move .feedTarget)) dest [] target [] endpoints []
  | .feedTarget => arcScoreCfg (some arcScoreStart) dest [] [] [] endpoints []
  | .archiveScore => arcScoreCfg (some (.move .restoreScore)) [] [arcScoreRowEnd] [] [] endpoints dest
  | .restoreScore => arcScoreCfg (some (.move .restoreEndpoints)) [] dest [] [] endpoints []
  | .restoreEndpoints => arcScoreCfg none [] dest [] [] [] []

private theorem arcScoreMoveOne (part : ArcScoreMove) (symbol : ArcScoreSymbol)
    (source dest target endpoints : List ArcScoreSymbol) :
    steinerUnaryGraphArcScoreMachine.step (arcScoreMoveCfg part (symbol::source) dest target endpoints) =
      some (arcScoreMoveCfg part source (symbol::dest) target endpoints) := by
  cases part with
  | feedDestination =>
    change some (⟨some (.move .feedDestination),arcScoreInitial,
      Function.update (Function.update (arcScoreTapes dest [] target (symbol::source) endpoints []) 19 source) 5
        (symbol::dest)⟩ : steinerUnaryGraphArcScoreMachine.Cfg) = _
    rw [arcScoreUpdate19,arcScoreUpdate5]
    rfl
  | feedTarget =>
    change some (⟨some (.move .feedTarget),arcScoreInitial,
      Function.update (Function.update (arcScoreTapes dest [] (symbol::source) [] endpoints []) 18 source) 5
        (symbol::dest)⟩ : steinerUnaryGraphArcScoreMachine.Cfg) = _
    rw [arcScoreUpdate18,arcScoreUpdate5]
    rfl
  | archiveScore =>
    change some (⟨some (.move .archiveScore),arcScoreInitial,
      Function.update (Function.update (arcScoreTapes [] (symbol::source) [] [] endpoints dest) 3 source) 21
        (symbol::dest)⟩ : steinerUnaryGraphArcScoreMachine.Cfg) = _
    rw [arcScoreUpdate3,arcScoreUpdate21]
    rfl
  | restoreScore =>
    change some (⟨some (.move .restoreScore),arcScoreInitial,
      Function.update (Function.update (arcScoreTapes [] dest [] [] endpoints (symbol::source)) 21 source) 3
        (symbol::dest)⟩ : steinerUnaryGraphArcScoreMachine.Cfg) = _
    rw [arcScoreUpdate21,arcScoreUpdate3]
    rfl
  | restoreEndpoints =>
    change some (⟨some (.move .restoreEndpoints),arcScoreInitial,
      Function.update (Function.update (arcScoreTapes [] dest [] [] (symbol::source) []) 20 source) 3
        (symbol::dest)⟩ : steinerUnaryGraphArcScoreMachine.Cfg) = _
    rw [arcScoreUpdate20,arcScoreUpdate3]
    rfl

private theorem arcScoreMoveLast (part : ArcScoreMove) (dest target endpoints : List ArcScoreSymbol) :
    steinerUnaryGraphArcScoreMachine.step (arcScoreMoveCfg part [] dest target endpoints) =
      some (arcScoreMoveDone part dest target endpoints) := by
  cases part with
  | feedDestination =>
    change some (⟨some (.move .feedTarget),arcScoreInitial,Function.update (arcScoreTapes dest [] target [] endpoints []) 19 []⟩ :
      steinerUnaryGraphArcScoreMachine.Cfg) = _
    rw [arcScoreUpdate19]
    rfl
  | feedTarget =>
    change some (⟨some arcScoreStart,arcScoreInitial,Function.update (arcScoreTapes dest [] [] [] endpoints []) 18 []⟩ :
      steinerUnaryGraphArcScoreMachine.Cfg) = _
    rw [arcScoreUpdate18]
    rfl
  | archiveScore =>
    change some (⟨some (.move .restoreScore),arcScoreInitial,Function.update (Function.update (arcScoreTapes [] [] [] [] endpoints dest) 3 []) 3 [arcScoreRowEnd]⟩ :
      steinerUnaryGraphArcScoreMachine.Cfg) = _
    rw [arcScoreUpdate3,arcScoreUpdate3]
    rfl
  | restoreScore =>
    change some (⟨some (.move .restoreEndpoints),arcScoreInitial,Function.update (arcScoreTapes [] dest [] [] endpoints []) 21 []⟩ :
      steinerUnaryGraphArcScoreMachine.Cfg) = _
    rw [arcScoreUpdate21]
    rfl
  | restoreEndpoints =>
    change some (⟨none,arcScoreInitial,Function.update (arcScoreTapes [] dest [] [] [] []) 20 []⟩ :
      steinerUnaryGraphArcScoreMachine.Cfg) = _
    rw [arcScoreUpdate20]
    rfl

private def arcScoreMove (part : ArcScoreMove) (source dest target endpoints : List ArcScoreSymbol) :
    ArcScoreRun (arcScoreMoveCfg part source dest target endpoints)
      (arcScoreMoveDone part (source.reverse++dest) target endpoints) (source.length+1) := by
  induction source generalizing dest with
  | nil => exact arcScoreOne (arcScoreMoveLast part dest target endpoints)
  | cons symbol source ih =>
    have first := arcScoreOne (arcScoreMoveOne part symbol source dest target endpoints)
    simpa only [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,Nat.add_comm] using
      arcScoreThen first (ih (symbol::dest))

private noncomputable def arcScoreMounted (endpoints : List ArcScoreSymbol) (c : ArcScoreLookup.Cfg) :
    steinerUnaryGraphArcScoreMachine.Cfg :=
  StackIndexEmbedding.configuration arcScoreLookupSlots (arcScoreTapes [] [] [] [] endpoints [])
    (arcScoreLookupTag.returningConfiguration (.move .archiveScore) c)

private theorem arcScoreMountedStep (endpoints : List ArcScoreSymbol) {a b : ArcScoreLookup.Cfg}
    (move : ArcScoreLookup.step a = some b) :
    steinerUnaryGraphArcScoreMachine.step (arcScoreMounted endpoints a) = some (arcScoreMounted endpoints b) := by
  have tagged := arcScoreLookupTag.step_embedded_return (.move .archiveScore) (base := ArcScoreLookup.m)
    (host := arcScoreLookupCode) (fun _ => rfl) move
  have embedded := StackIndexEmbedding.step_on arcScoreLookupSlots (base := arcScoreLookupCode)
    (arcScoreTapes [] [] [] [] endpoints []) (arcScoreLookupTag.returningConfiguration (.move .archiveScore) a)
  rw [tagged] at embedded
  rcases a with ⟨label,r,tapes⟩
  cases label with
  | none => contradiction
  | some _ => exact embedded

private theorem arcScoreMountedTapes (port : Fin 18) (word endpoints : List ArcScoreSymbol)
    (active : Fin 18 → List ArcScoreSymbol) (shape : ∀ i, active i = if i = port then word else []) :
    let passive := arcScoreTapes [] [] [] [] endpoints []
    StackIndexEmbedding.tapesAt arcScoreLookupSlots active passive =
      Function.update passive (arcScoreLookupSlots port) word := by
  dsimp only
  funext i
  by_cases mounted : ∃ j, arcScoreLookupSlots j = i
  · obtain ⟨j,rfl⟩ := mounted
    rw [StackIndexEmbedding.tapesAt_image,shape]
    by_cases same : j = port
    · subst j; simp
    · have clear : arcScoreLookupSlots j ≠ 20 := by
        intro equal
        have number : j.val = 20 := congrArg Fin.val equal
        omega
      rw [Function.update_of_ne (arcScoreLookupSlots.injective.ne same),ite_eq_right same]
      simp [arcScoreTapes,clear]
  · have outside : ∀ j, arcScoreLookupSlots j ≠ i := fun j eq => mounted ⟨j,eq⟩
    rw [StackIndexEmbedding.tapesAt_extra _ _ _ outside,Function.update_of_ne (outside port).symm]

private theorem arcScoreLookupInit (endpoints : List ArcScoreSymbol) (word : List SteinerUnaryCappedRowsSymbol) :
    arcScoreMounted endpoints (initList ArcScoreLookup word) =
      arcScoreCfg (some arcScoreStart) (word.map arcScoreGraphSymbol) [] [] [] endpoints [] := by
  apply congrArg (fun stk : Fin 22 → List ArcScoreSymbol =>
    (⟨some arcScoreStart,arcScoreInitial,stk⟩ : steinerUnaryGraphArcScoreMachine.Cfg))
  refine (arcScoreMountedTapes 5 (word.map arcScoreGraphSymbol) endpoints _ ?_).trans
    (arcScoreUpdate5 [] [] [] [] endpoints [] (word.map arcScoreGraphSymbol))
  intro i
  change ((initList ArcScoreLookup word).stk i).map arcScoreGraphSymbol = _
  by_cases eq : i = 5
  · subst i; rfl
  · simp [initList,ArcScoreLookup,steinerUnaryGraphHopLookupMachine,eq]

private theorem arcScoreLookupHalt (endpoints : List ArcScoreSymbol) (word : List SteinerUnaryCappedRowsSymbol) :
    arcScoreMounted endpoints (haltList ArcScoreLookup word) =
      arcScoreCfg (some (.move .archiveScore)) [] (word.map arcScoreGraphSymbol) [] [] endpoints [] := by
  apply congrArg (fun stk : Fin 22 → List ArcScoreSymbol =>
    (⟨some (.move .archiveScore),arcScoreInitial,stk⟩ : steinerUnaryGraphArcScoreMachine.Cfg))
  refine (arcScoreMountedTapes 3 (word.map arcScoreGraphSymbol) endpoints _ ?_).trans
    (arcScoreUpdate3 [] [] [] [] endpoints [] (word.map arcScoreGraphSymbol))
  intro i
  change ((haltList ArcScoreLookup word).stk i).map arcScoreGraphSymbol = _
  by_cases eq : i = 3
  · subst i; rfl
  · simp [haltList,ArcScoreLookup,steinerUnaryGraphHopLookupMachine,eq]

private noncomputable def arcScoreRunLookup (endpoints : List ArcScoreSymbol)
    {input output : List SteinerUnaryCappedRowsSymbol} {time : ℕ}
    (run : TM2OutputsInTime ArcScoreLookup input (some output) time) :
    ArcScoreRun (arcScoreCfg (some arcScoreStart) (input.map arcScoreGraphSymbol) [] [] [] endpoints [])
      (arcScoreCfg (some (.move .archiveScore)) [] (output.map arcScoreGraphSymbol) [] [] endpoints []) time := by
  have lifted := iterate_map_some (base := ArcScoreLookup.step) (arcScoreMounted endpoints)
    (fun move => arcScoreMountedStep endpoints move) run.steps run.evals_in_steps
  change _ = some (arcScoreMounted endpoints (haltList ArcScoreLookup output)) at lifted
  rw [arcScoreLookupInit,arcScoreLookupHalt] at lifted
  exact ⟨⟨run.steps,lifted⟩,run.steps_le_m⟩

private theorem arcScoreInit (word : List ArcScoreSymbol) :
    initList steinerUnaryGraphArcScoreMachine word = arcScoreCfg (some (.scan .target)) word [] [] [] [] [] := by
  apply congrArg (fun stk : Fin 22 → List ArcScoreSymbol =>
    (⟨some (.scan .target),arcScoreInitial,stk⟩ : steinerUnaryGraphArcScoreMachine.Cfg))
  funext i
  simp [steinerUnaryGraphArcScoreMachine,arcScoreTapes]

private theorem arcScoreHalt (word : List ArcScoreSymbol) :
    haltList steinerUnaryGraphArcScoreMachine word = arcScoreCfg none [] word [] [] [] [] := by
  apply congrArg (fun stk : Fin 22 → List ArcScoreSymbol =>
    (⟨none,arcScoreInitial,stk⟩ : steinerUnaryGraphArcScoreMachine.Cfg))
  funext i
  by_cases atOutput : i = 3
  · subst i; rfl
  · simp [steinerUnaryGraphArcScoreMachine,arcScoreTapes,atOutput]

private def arcScoreFieldWord (n : ℕ) : List ArcScoreSymbol := arcScoreTallies n++[arcScoreFieldEnd]

private theorem arcScoreFieldReverse (n : ℕ) : (arcScoreFieldWord n).reverse = arcScoreFieldEnd::arcScoreTallies n := by
  simp only [arcScoreFieldWord,arcScoreTallies,List.reverse_append,List.reverse_singleton,List.reverse_replicate,
    List.singleton_append]

private theorem arcScoreFieldPrepend (n : ℕ) (rest : List ArcScoreSymbol) :
    arcScoreTallies n++arcScoreFieldEnd::rest = arcScoreFieldWord n++rest := by
  simp only [arcScoreFieldWord,List.append_assoc,List.singleton_append]

private theorem arcScoreFieldsMapped (fields : List ℕ) :
    (encodeSteinerUnaryRoundPriorVector fields).map arcScoreGraphSymbol = fields.flatMap arcScoreFieldWord := by
  simp only [encodeSteinerUnaryRoundPriorVector,List.map_flatMap,List.map_append,List.map_replicate,List.map_singleton]
  rfl

private theorem arcScoreLookupMapped (n : ℕ) :
    (encodeSteinerUnaryHopLookupResult (some n)).map arcScoreGraphSymbol = arcScoreFieldWord n := by
  simp only [encodeSteinerUnaryHopLookupResult,arcScoreFieldWord,List.map_append,List.map_replicate,List.map_singleton]
  rfl

/-- The assembled record contains source, destination, and exact hop
score, with a zero count in the final field. -/
theorem steinerUnaryGraphArcScoreAnswer_fields {n : ℕ} (rows : List (Fin n × Fin n))
    (arc : Fin n × Fin n) (target : Fin n) :
    steinerUnaryGraphArcScoreAnswer rows arc target =
      arcScoreFieldWord arc.1.val++arcScoreFieldWord arc.2.val++
        arcScoreFieldWord (hops rows.toFinset arc.2 target)++[arcScoreRowEnd] := by
  obtain ⟨u,v⟩ := arc
  simp only [steinerUnaryGraphArcScoreAnswer,steinerUnaryDecreasingArcRows,List.map_cons,List.map_nil,
    encodeSteinerUnaryDecreasingArcRows_cons,List.replicate_zero,List.nil_append,
    arcScoreFieldWord,List.append_assoc,List.cons_append]
  rfl

private theorem arcScoreLookupTimeMono : Monotone steinerUnaryGraphHopLookupTime := by
  intro x y le
  rw [← steinerUnaryGraphHopLookupPolynomial_eval,← steinerUnaryGraphHopLookupPolynomial_eval,
    Polynomial.eval_eq_sum_range,Polynomial.eval_eq_sum_range]
  exact Finset.sum_le_sum (fun _ _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left le _))

/-- The graph lookup and the record assembly both fit a polynomial
in the original typed graph and three unary fields. -/
def steinerUnaryGraphArcScoreTime (X : ℕ) : ℕ := steinerUnaryGraphHopLookupTime X+3*X+5

/-- Query the original graph and return the same scored row that the
native next-step search expects. -/
noncomputable def steinerUnaryGraphArcScoreMachine_run {n : ℕ} (rows : List (Fin n × Fin n))
    (arc : Fin n × Fin n) (target : Fin n) :
    let input := encodeSteinerUnaryGraphArcScore rows arc target
    TM2OutputsInTime steinerUnaryGraphArcScoreMachine input (some (steinerUnaryGraphArcScoreAnswer rows arc target))
      (steinerUnaryGraphArcScoreTime input.length) := by
  let t := target.val
  let u := arc.1.val
  let v := arc.2.val
  let G := encodeSteinerUnaryGraphHopCodes rows
  let graph := G.map arcScoreGraphSymbol
  let f := arcScoreFieldWord
  let T := (f t).reverse
  let U := (f u).reverse
  let V := (f v).reverse
  let ends := V++U
  let distance := hops rows.toFinset arc.2 target
  let score := f distance
  let Q := encodeSteinerUnaryGraphHopLookup rows arc.2 target
  let frame := encodeSteinerUnaryGraphArcScore rows arc target
  let X := frame.length
  have frameShape : frame = f t++(f u++(f v++graph)) := by
    simp only [frame,encodeSteinerUnaryGraphArcScore,List.map_append,arcScoreFieldsMapped,List.flatMap_cons,
      List.flatMap_nil,List.append_nil,List.append_assoc,f,t,u,v,graph,G]
  have queryShape : Q.map arcScoreGraphSymbol = f t++(f v++graph) := by
    simp only [Q,encodeSteinerUnaryGraphHopLookup,List.map_append,arcScoreFieldsMapped,List.flatMap_cons,
      List.flatMap_nil,List.append_nil,List.append_assoc,f,t,v,graph,G]
  have readTarget := arcScoreScan .target t (f u++(f v++graph)) [] [] [] []
  have readSource := arcScoreScan .source u (f v++graph) T [] [] []
  have readDestination := arcScoreScan .destination v graph T [] U []
  simp only [arcScoreFieldPrepend,← arcScoreFieldReverse,List.nil_append,List.append_nil,
    arcScoreSaveCfg,arcScoreNextField] at readTarget readSource readDestination
  have feedDestination := arcScoreMove .feedDestination V graph T ends
  have feedTarget := arcScoreMove .feedTarget T (f v++graph) [] ends
  simp only [V,T,List.reverse_reverse,List.length_reverse] at feedDestination feedTarget
  have child := arcScoreRunLookup ends (steinerUnaryGraphHopLookupMachine_run rows arc.2 target)
  change ArcScoreRun (arcScoreCfg (some arcScoreStart) (Q.map arcScoreGraphSymbol) [] [] [] ends [])
    (arcScoreCfg (some (.move .archiveScore)) [] ((encodeSteinerUnaryHopLookupResult (some distance)).map arcScoreGraphSymbol)
      [] [] ends []) (steinerUnaryGraphHopLookupTime Q.length) at child
  rw [queryShape,arcScoreLookupMapped] at child
  have saveScore := arcScoreMove .archiveScore score [] [] ends
  rw [List.append_nil] at saveScore
  have restoreScore := arcScoreMove .restoreScore score.reverse [arcScoreRowEnd] [] ends
  rw [List.reverse_reverse,List.length_reverse] at restoreScore
  have restoreEndpoints := arcScoreMove .restoreEndpoints ends (score++[arcScoreRowEnd]) [] []
  have endpointShape : ends.reverse = f u++f v := by
    simp only [ends,U,V,List.reverse_append,List.reverse_reverse]
  rw [endpointShape] at restoreEndpoints
  have header := arcScoreThen (arcScoreThen readTarget readSource) readDestination
  have prepared := arcScoreThen (arcScoreThen header feedDestination) feedTarget
  have result := arcScoreThen (arcScoreThen (arcScoreThen (arcScoreThen prepared child) saveScore) restoreScore)
    restoreEndpoints
  change ArcScoreRun (initList steinerUnaryGraphArcScoreMachine frame)
    (haltList steinerUnaryGraphArcScoreMachine (steinerUnaryGraphArcScoreAnswer rows arc target)) _
  rw [arcScoreInit,arcScoreHalt,frameShape,steinerUnaryGraphArcScoreAnswer_fields]
  simp only [List.append_assoc] at result ⊢
  refine ⟨result.toEvalsTo,result.steps_le_m.trans ?_⟩
  have inputSize : X = t+u+v+G.length+3 := by
    change frame.length = _
    rw [frameShape]
    simp only [f,arcScoreFieldWord,graph,List.length_append,List.length_replicate,List.length_cons,List.length_nil,
      List.length_map]
    omega
  have querySize : Q.length = t+v+G.length+2 := by
    have mapped := congrArg List.length queryShape
    simp only [f,arcScoreFieldWord,graph,List.length_append,List.length_replicate,List.length_cons,List.length_nil,
      List.length_map] at mapped
    omega
  have time := arcScoreLookupTimeMono (show Q.length ≤ X by omega)
  have distanceBound := steinerHops_le_cap rows.toFinset arc.2 target
  change distance ≤ Fintype.card (Fin n)+1 at distanceBound
  rw [Fintype.card_fin] at distanceBound
  have graphBound : n+1 ≤ G.length := by
    simp only [G,encodeSteinerUnaryGraphHopCodes,List.length_map,encodeSteinerUnaryGraphQueryFrame_length]
    omega
  change _ ≤ steinerUnaryGraphArcScoreTime X
  simp only [steinerUnaryGraphArcScoreTime,ends,U,V,List.length_reverse,score,f,arcScoreFieldWord,
    List.length_append,List.length_replicate,List.length_cons,List.length_nil]
  omega

/-- The native transition polynomial accounts for the extra archive
moves and the exact one-query lookup. -/
noncomputable def steinerUnaryGraphArcScoreMachine_polytime :
    TM2ComputableInPolyTime
      (fun input : Σ n : ℕ, List (Fin n × Fin n) × (Fin n × Fin n) × Fin n =>
        encodeSteinerUnaryGraphArcScore input.2.1 input.2.2.1 input.2.2.2)
      id (fun input => steinerUnaryGraphArcScoreAnswer input.2.1 input.2.2.1 input.2.2.2) where
  tm := steinerUnaryGraphArcScoreMachine
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time := steinerUnaryGraphHopLookupPolynomial+Polynomial.C 3*Polynomial.X+Polynomial.C 5
  outputsFun input := by
    simpa only [Equiv.refl,List.map_id_fun,id_eq,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,
      Polynomial.eval_X,steinerUnaryGraphHopLookupPolynomial_eval,steinerUnaryGraphArcScoreTime] using
      steinerUnaryGraphArcScoreMachine_run input.2.1 input.2.2.1 input.2.2.2

end OnlineReachabilityPreservers
