import OnlineReachabilityPreservers.SteinerUnaryForestOriginalWeightedTraceMachine

/-! Read the final compact table after the archived weighted cuts. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

/-- Keep the input trace alphabet and the capacity packet alphabet on separate branches. -/
abbrev SteinerForestWeightedFinalTableSymbol := SteinerForestWeightedStartupSymbol ⊕ SteinerWeightedCapacityTableSymbol
private abbrev FinalTableSymbol := SteinerForestWeightedFinalTableSymbol

private instance : DecidableEq FinalTableSymbol :=
  @instDecidableEqSum _ _ instDecidableEqSteinerForestWeightedStartupSymbol
    (inferInstanceAs (DecidableEq (Unit ⊕ (Unit ⊕ (Bool ⊕ (Bool ⊕ Option Bool))))))

/-- The extractor reads the actual serialized weighted trace. -/
def encodeSteinerUnaryForestWeightedFinalTableInput {n : ℕ} (table : List (BinaryWeightedPairRow (Fin n)))
    (cuts : List (List (Fin n × Fin n))) : List FinalTableSymbol :=
  (encodeSteinerUnaryForestOriginalWeightedTraceResult table cuts).map Sum.inl

/-- The resulting compact table uses the existing capacity packet alphabet. -/
def steinerUnaryForestWeightedFinalTableAnswer {n : ℕ} (table : List (BinaryWeightedPairRow (Fin n))) :
    List SteinerWeightedCapacityTableSymbol :=
  (encodeSteinerUnaryWeightedStateTable table).map fun symbol => Sum.inr (steinerWeightedCapacityFrameSymbol symbol)

/-- Only the one shared capacity context is needed in front of the extracted table. -/
theorem encodeSteinerUnaryWeightedCapacityPackets_finalTable {n : ℕ} (free : List (Fin n × Fin n))
    (ceiling : List Bool) (supply : ℕ) (table : List (BinaryWeightedPairRow (Fin n))) :
    encodeSteinerUnaryWeightedCapacityPackets free ceiling supply table =
      (encodeSteinerUnaryWeightedCapacityContext free ceiling supply).map Sum.inr ++
        Sum.inl () :: steinerUnaryForestWeightedFinalTableAnswer table := rfl

private def finalTableTraceSymbol (symbol : SteinerWeightedStoredTraceSymbol) : FinalTableSymbol :=
  .inl (steinerForestWeightedStartupSymbol (steinerWeightedSharedTraceStoredSymbol symbol))

private def finalTableBoundary : FinalTableSymbol := finalTableTraceSymbol (.inl ())

private def finalTableWire (symbol : SteinerWeightedCapacityTableSymbol) : FinalTableSymbol :=
  finalTableTraceSymbol (.inr (.inr (.inr (.inr symbol))))

private def finalTableRead (symbol : FinalTableSymbol) : Option SteinerWeightedCapacityTableSymbol :=
  match symbol with
  | .inl (.inl (.inl (.inr (.inr (.inr (.inr (.inr (.inr row)))))))) => some row
  | _ => none

private def finalTableArchive {n : ℕ} (cuts : List (List (Fin n × Fin n))) : List FinalTableSymbol :=
  (steinerForestOriginalWeightedTraceCutArchive cuts).map fun piece => finalTableTraceSymbol (.inr piece)

private theorem finalTableArchive_clean {n : ℕ} (cuts : List (List (Fin n × Fin n))) :
    finalTableBoundary ∉ finalTableArchive cuts := by
  intro present
  obtain ⟨piece, _, same⟩ := List.mem_map.mp present
  simp only [finalTableBoundary,finalTableTraceSymbol,steinerForestWeightedStartupSymbol,steinerWeightedSharedTraceStoredSymbol,
    Sum.inl.injEq,Sum.inr.injEq,reduceCtorEq] at same

private theorem finalTableInputShape {n : ℕ} (table : List (BinaryWeightedPairRow (Fin n)))
    (cuts : List (List (Fin n × Fin n))) :
    encodeSteinerUnaryForestWeightedFinalTableInput table cuts =
      finalTableArchive cuts ++ finalTableBoundary :: (steinerUnaryForestWeightedFinalTableAnswer table).map finalTableWire := by
  rw [encodeSteinerUnaryForestWeightedFinalTableInput,encodeSteinerUnaryForestOriginalWeightedTraceResult_split]
  simp only [steinerUnaryWeightedStoredStepTable,steinerUnaryForestWeightedFinalTableAnswer,List.map_append,
    List.map_cons,List.map_map,Function.comp_def,finalTableArchive,finalTableTraceSymbol,finalTableBoundary,finalTableWire]
  rfl

private inductive ForestWeightedFinalTableLabel where
  | skipCuts | packTable | restore
  deriving DecidableEq

private instance : Fintype ForestWeightedFinalTableLabel where
  elems := {.skipCuts,.packTable,.restore}
  complete := by intro label; cases label <;> simp

private abbrev FinalTableRegister := Option FinalTableSymbol
private abbrev FinalTableCode := StackMachineTag.Program (Fin 3) FinalTableSymbol ForestWeightedFinalTableLabel FinalTableRegister

private def finalTableNext (label : ForestWeightedFinalTableLabel) : FinalTableCode :=
  load (fun _ => none) (goto fun _ => label)

private def finalTableRestore : StackPrefixMove (Fin 3) FinalTableSymbol ForestWeightedFinalTableLabel FinalTableRegister where
  source := 1
  destination := 2
  apart := by decide
  delimiter := none
  insert := []
  again := .restore
  after := none
  initial := none
  record := id
  read := id
  read_record _ := rfl

private def finalTableProgram : ForestWeightedFinalTableLabel → FinalTableCode
  | .skipCuts => pop 0 (fun _ seen => seen) <|
      branch Option.isSome
        (branch (fun seen => decide (seen = some finalTableBoundary)) (finalTableNext .packTable) (finalTableNext .skipCuts))
        (load (fun _ => none) halt)
  | .packTable => pop 0 (fun _ seen => seen) <|
      branch (fun seen => (seen.bind finalTableRead).isSome)
        (push 1 (fun seen => Sum.inr ((seen.bind finalTableRead).getD default)) (finalTableNext .packTable))
        (finalTableNext .restore)
  | .restore => finalTableRestore.code

/-- Skip the cut archive, unwrap the native stored rows and return them in order. -/
abbrev steinerUnaryForestWeightedFinalTableMachine : FinTM2 where
  K := Fin 3
  k₀ := 0
  k₁ := 2
  Γ _ := FinalTableSymbol
  Λ := ForestWeightedFinalTableLabel
  σ := FinalTableRegister
  m := finalTableProgram
  main := .skipCuts
  initialState := none

private def finalTableTapes (input scratch output : List FinalTableSymbol) : Fin 3 → List FinalTableSymbol :=
  fun slot => if slot = 0 then input else if slot = 1 then scratch else output

private theorem finalTableUpdateInput (input scratch output word : List FinalTableSymbol) :
    Function.update (finalTableTapes input scratch output) 0 word = finalTableTapes word scratch output := by
  funext slot
  fin_cases slot <;> simp [finalTableTapes,Function.update]

private theorem finalTableUpdateScratch (input scratch output word : List FinalTableSymbol) :
    Function.update (finalTableTapes input scratch output) 1 word = finalTableTapes input word output := by
  funext slot
  fin_cases slot <;> simp [finalTableTapes,Function.update]

private theorem finalTableUpdateOutput (input scratch output word : List FinalTableSymbol) :
    Function.update (finalTableTapes input scratch output) 2 word = finalTableTapes input scratch word := by
  funext slot
  fin_cases slot <;> simp [finalTableTapes,Function.update]

private def finalTableCfg (label : Option ForestWeightedFinalTableLabel) (input scratch output : List FinalTableSymbol) :
    steinerUnaryForestWeightedFinalTableMachine.Cfg := ⟨label,none,finalTableTapes input scratch output⟩

private abbrev FinalTableRun (a b : steinerUnaryForestWeightedFinalTableMachine.Cfg) (clock : ℕ) :=
  EvalsToInTime steinerUnaryForestWeightedFinalTableMachine.step a (some b) clock

private def finalTableOne {a b : steinerUnaryForestWeightedFinalTableMachine.Cfg}
    (transition : steinerUnaryForestWeightedFinalTableMachine.step a = some b) : FinalTableRun a b 1 :=
  ⟨⟨1,transition⟩,le_rfl⟩

private def finalTableThen {a b c : steinerUnaryForestWeightedFinalTableMachine.Cfg} {first second : ℕ}
    (left : FinalTableRun a b first) (right : FinalTableRun b c second) : FinalTableRun a c (first + second) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ left right

private def finalTableSkip (archive tail : List FinalTableSymbol) (clean : finalTableBoundary ∉ archive) :
    FinalTableRun (finalTableCfg (some .skipCuts) (archive ++ finalTableBoundary :: tail) [] [])
      (finalTableCfg (some .packTable) tail [] []) (archive.length+1) := by
  induction archive with
  | nil =>
    refine finalTableOne ?_
    change some (TM2.stepAux (finalTableProgram .skipCuts) none (finalTableTapes (finalTableBoundary::tail) [] [])) = _
    have head : finalTableTapes (finalTableBoundary::tail) [] [] 0 = finalTableBoundary::tail := rfl
    simp only [finalTableProgram,TM2.stepAux,head,List.head?_cons,List.tail_cons,Option.isSome_some,Bool.cond_true,
      decide_true,finalTableNext,finalTableUpdateInput]
    rfl
  | cons symbol archive ih =>
    have unequal : symbol ≠ finalTableBoundary := fun same => clean (same ▸ List.mem_cons_self)
    have whole : finalTableBoundary ∉ archive := fun present => clean (List.mem_cons_of_mem _ present)
    have one : FinalTableRun (finalTableCfg (some .skipCuts) ((symbol::archive) ++ finalTableBoundary::tail) [] [])
        (finalTableCfg (some .skipCuts) (archive ++ finalTableBoundary::tail) [] []) 1 := by
      refine finalTableOne ?_
      change some (TM2.stepAux (finalTableProgram .skipCuts) none
        (finalTableTapes (symbol::(archive ++ finalTableBoundary::tail)) [] [])) = _
      have head : finalTableTapes (symbol::(archive ++ finalTableBoundary::tail)) [] [] 0 =
          symbol::(archive ++ finalTableBoundary::tail) := rfl
      simp only [finalTableProgram,TM2.stepAux,head,List.head?_cons,List.tail_cons,Option.isSome_some,Bool.cond_true,
        Option.some.injEq,unequal,decide_false,Bool.cond_false,finalTableNext,finalTableUpdateInput]
      rfl
    simpa only [List.length_cons,Nat.add_left_comm,Nat.add_comm] using finalTableThen one (ih whole)

private def finalTablePack (word : List SteinerWeightedCapacityTableSymbol) (scratch : List FinalTableSymbol) :
    FinalTableRun (finalTableCfg (some .packTable) (word.map finalTableWire) scratch [])
      (finalTableCfg (some .restore) [] ((word.map Sum.inr).reverse ++ scratch) []) (word.length+1) := by
  induction word generalizing scratch with
  | nil =>
    refine finalTableOne ?_
    change some (TM2.stepAux (finalTableProgram .packTable) none (finalTableTapes [] scratch [])) = _
    have empty : finalTableTapes [] scratch [] 0 = [] := rfl
    simp only [finalTableProgram,TM2.stepAux,empty,List.head?_nil,List.tail_nil,Option.bind_none,Option.isSome_none,
      Bool.cond_false,finalTableNext,finalTableUpdateInput]
    rfl
  | cons symbol word ih =>
    have read : finalTableRead (finalTableWire symbol) = some symbol := rfl
    have one : FinalTableRun (finalTableCfg (some .packTable) ((symbol::word).map finalTableWire) scratch [])
        (finalTableCfg (some .packTable) (word.map finalTableWire) (Sum.inr symbol::scratch) []) 1 := by
      refine finalTableOne ?_
      change some (TM2.stepAux (finalTableProgram .packTable) none
        (finalTableTapes (finalTableWire symbol::word.map finalTableWire) scratch [])) = _
      have source : finalTableTapes (finalTableWire symbol::word.map finalTableWire) scratch [] 0 =
          finalTableWire symbol::word.map finalTableWire := rfl
      have target : finalTableTapes (word.map finalTableWire) scratch [] 1 = scratch := rfl
      simp only [finalTableProgram,TM2.stepAux,source,List.head?_cons,List.tail_cons,Option.bind_some,read,
        Option.isSome_some,Bool.cond_true,Option.getD_some,finalTableUpdateInput,target,finalTableUpdateScratch,finalTableNext]
      rfl
    simpa only [List.map_cons,List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,
      Nat.add_left_comm,Nat.add_comm] using finalTableThen one (ih (Sum.inr symbol::scratch))

private def finalTableFinish (word : List FinalTableSymbol) :
    FinalTableRun (finalTableCfg (some .restore) [] word.reverse []) (finalTableCfg none [] [] word) (word.length+1) := by
  have move := finalTableRestore.runAll (host := finalTableProgram) rfl word.reverse (finalTableTapes [] word.reverse []) rfl rfl
  have empty : finalTableTapes [] word.reverse [] 2 = [] := rfl
  change EvalsToInTime (TM2.step finalTableProgram) ⟨some .restore,none,finalTableTapes [] word.reverse []⟩
    (some ⟨none,none,finalTableTapes [] [] word⟩) (word.length+1)
  simpa only [StackPrefixMove.afterTapes,finalTableRestore,finalTableUpdateOutput,finalTableUpdateScratch,List.tail_nil,
    empty,List.nil_append,List.append_nil,List.reverse_reverse,List.length_reverse] using move

/-- The extractor spends at most two transitions per input symbol and two boundary transitions. -/
def steinerUnaryForestWeightedFinalTableMachine_run {n : ℕ} (table : List (BinaryWeightedPairRow (Fin n)))
    (cuts : List (List (Fin n × Fin n))) :
    let input := encodeSteinerUnaryForestWeightedFinalTableInput table cuts
    TM2OutputsInTime steinerUnaryForestWeightedFinalTableMachine input
      (some ((steinerUnaryForestWeightedFinalTableAnswer table).map Sum.inr)) (2*input.length+2) := by
  let archive := finalTableArchive cuts
  let word := steinerUnaryForestWeightedFinalTableAnswer table
  let raw := encodeSteinerUnaryForestWeightedFinalTableInput table cuts
  have input : raw = archive ++ finalTableBoundary :: word.map finalTableWire := finalTableInputShape table cuts
  have pack := finalTablePack word []
  rw [List.append_nil] at pack
  have run := finalTableThen (finalTableThen (finalTableSkip archive (word.map finalTableWire) (finalTableArchive_clean cuts)) pack)
    (finalTableFinish (word.map Sum.inr))
  have start : initList steinerUnaryForestWeightedFinalTableMachine raw =
      finalTableCfg (some .skipCuts) (archive++finalTableBoundary::word.map finalTableWire) [] [] := by
    rw [show raw = _ from input]
    apply congrArg (TM2.Cfg.mk (some ForestWeightedFinalTableLabel.skipCuts) none)
    funext slot
    fin_cases slot <;> rfl
  have last : haltList steinerUnaryForestWeightedFinalTableMachine (word.map Sum.inr) =
      finalTableCfg none [] [] (word.map Sum.inr) := by
    apply congrArg (TM2.Cfg.mk none none)
    funext slot
    fin_cases slot <;> rfl
  change EvalsToInTime _ _ (some _) _
  rw [start,last]
  refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
  change _ ≤ 2*raw.length+2
  rw [show raw = _ from input]
  simp only [List.length_append,List.length_cons,List.length_map]
  omega

/-- The linear certificate applies to the actual zero-start weighted output for each original trace. -/
noncomputable def steinerUnaryForestWeightedFinalTableMachine_fromOriginal {n : ℕ} (h : ℕ)
    (edges requests : List (Fin n × Fin n)) :
    let prepared := steinerUnaryWeightedForestInput edges.toFinset h requests
    let out := steinerWeightedStoredTraceFromZeroRows prepared.paid prepared.prices prepared.requests
    let input := (steinerUnaryForestOriginalWeightedTraceAnswer h edges requests).map Sum.inl
    TM2OutputsInTime steinerUnaryForestWeightedFinalTableMachine input
      (some ((steinerUnaryForestWeightedFinalTableAnswer out.1).map Sum.inr)) (2*input.length+2) := by
  let prepared := steinerUnaryWeightedForestInput edges.toFinset h requests
  let out := steinerWeightedStoredTraceFromZeroRows prepared.paid prepared.prices prepared.requests
  rw [steinerUnaryForestOriginalWeightedTraceAnswer_fromZero]
  exact steinerUnaryForestWeightedFinalTableMachine_run out.1 out.2

/-- Two linear scans and a reverse pass give a fixed finite-stack polynomial certificate. -/
noncomputable def steinerUnaryForestWeightedFinalTableMachine_polytime :
    TM2ComputableInPolyTime
      (fun input : Σ n : ℕ, List (BinaryWeightedPairRow (Fin n)) × List (List (Fin n × Fin n)) =>
        encodeSteinerUnaryForestWeightedFinalTableInput input.2.1 input.2.2)
      id (fun input => (steinerUnaryForestWeightedFinalTableAnswer input.2.1).map
        (Sum.inr : SteinerWeightedCapacityTableSymbol → FinalTableSymbol)) where
  tm := steinerUnaryForestWeightedFinalTableMachine
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time := Polynomial.C 2*Polynomial.X+Polynomial.C 2
  outputsFun input := by
    simpa only [Equiv.refl,id_eq,List.map_id_fun,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X] using
      steinerUnaryForestWeightedFinalTableMachine_run input.2.1 input.2.2

end OnlineReachabilityPreservers
