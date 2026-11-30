import OnlineReachabilityPreservers.SteinerUnaryForestOriginalCanonicalRoundMachine

/-! Merge the previous purchases with a completed current rounding graph. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev RoundUnionSymbol := SteinerForestScheduledLegEndpointSymbol
private abbrev RoundUnionChild := steinerUnaryCanonicalGraphWordMachine
private def roundUnionBoundary : RoundUnionSymbol := Sum.inl ()
private def roundUnionFinished : RoundUnionSymbol := Sum.inr (Sum.inr (Sum.inl (some .finished)))
private def roundUnionWire (atom : SteinerUnaryCappedRowsSymbol) : RoundUnionSymbol :=
  Sum.inr (Sum.inl (Sum.inr (Sum.inr atom)))
private def roundUnionEnd : RoundUnionSymbol := roundUnionWire (.inr none)
private def roundUnionCount (n : ℕ) : List RoundUnionSymbol :=
  (encodeSteinerUnaryArcEnumerationInput n).map (roundUnionWire ∘ Sum.inr)
private def roundUnionRows {n : ℕ} (rows : List (Fin n × Fin n)) : List RoundUnionSymbol :=
  (encodeSteinerUnaryArcRows (rows.map steinerUnaryArcValues)).map (roundUnionWire ∘ Sum.inr)

/-- Supply the two graph words with their full original vertex headers. -/
def encodeSteinerForestRoundGraphUnion {n : ℕ} (prior current : Arcs (Fin n)) : List RoundUnionSymbol :=
  steinerForestCanonicalRoundGraphWord prior++roundUnionBoundary::steinerForestCanonicalRoundGraphWord current

private theorem roundUnionInput {n : ℕ} (rows : List (Fin n × Fin n)) :
    (encodeSteinerUnaryGraphHopCodes rows).map roundUnionWire =
      roundUnionCount n++roundUnionEnd::roundUnionRows rows := by
  simp only [encodeSteinerUnaryGraphHopCodes,encodeSteinerUnaryGraphQueryFrame,roundUnionCount,roundUnionRows,
    roundUnionEnd,List.map_append,List.map_cons,List.map_map,Function.comp_def]

private theorem roundUnionRowsAppend {n : ℕ} (a b : List (Fin n × Fin n)) :
    roundUnionRows (a++b) = roundUnionRows a++roundUnionRows b := by
  simp only [roundUnionRows,List.map_append,encodeSteinerUnaryArcRows_append]

private theorem roundUnionArcSet {n : ℕ} (G : Arcs (Fin n)) : (steinerPresentArcQueries G).toFinset = G := by
  ext a
  simp only [List.mem_toFinset,steinerPresentArcQueries_mem]

/-- The canonical accumulated graph has a uniform size bound in the original vertex count. -/
theorem steinerForestCanonicalRoundGraphWord_length_le {n : ℕ} (G : Arcs (Fin n)) :
    (steinerForestCanonicalRoundGraphWord G).length ≤ n+2+2*n^3 := by
  let rows := steinerPresentArcQueries G
  have rowBound := steinerUnaryCanonicalArcAnswer_length_le rows
  simp only [steinerUnaryCanonicalArcAnswer,List.length_map,rows,roundUnionArcSet] at rowBound
  change (roundUnionFinished::(encodeSteinerUnaryGraphHopCodes rows).map roundUnionWire).length ≤ _
  rw [roundUnionInput]
  simp only [List.length_cons,List.length_append,roundUnionCount,roundUnionRows,List.length_map,
    encodeSteinerUnaryArcEnumerationInput,List.length_replicate]
  change (encodeSteinerUnaryArcRows (rows.map steinerUnaryArcValues)).length ≤ _ at rowBound
  omega

private instance : DecidableEq SteinerForestRoundingJobLegSymbol :=
  inferInstanceAs (DecidableEq (Bool ⊕ (SteinerUnaryRoundingRowSymbol ⊕ SteinerSeedLowCellLookupSymbol)))
private instance : DecidableEq SteinerForestOriginalTierPacketSymbol :=
  inferInstanceAs (DecidableEq (Unit ⊕ (SteinerForestOriginalRankedTierSymbol ⊕ SteinerSeedLowCellLookupSymbol)))
private instance : DecidableEq SteinerForestScheduledJobChoiceSymbol :=
  inferInstanceAs (DecidableEq (Option SteinerForestScheduledTierOutcome ⊕ SteinerForestScheduledTierFrameSymbol))
private instance : DecidableEq SteinerGraphSeedStartSymbol :=
  inferInstanceAs (DecidableEq (Unit ⊕ (Bool ⊕ (Bool ⊕ Option Bool))))
private instance : Fintype RoundUnionSymbol := (steinerUnaryForestOriginalCanonicalRoundMachine 0).Γk₀Fin
private instance : Fintype RoundUnionChild.Λ := RoundUnionChild.ΛFin
private instance : Fintype RoundUnionChild.σ := RoundUnionChild.σFin

private inductive ForestRoundUnionMove where
  | prior | current | feed
  deriving DecidableEq
private instance : Fintype ForestRoundUnionMove where
  elems := {.prior,.current,.feed}
  complete move := by cases move <;> decide

private inductive ForestRoundUnionLabel where
  | beginPrior | beginCurrent | skipCount | mark
  | move (part : ForestRoundUnionMove)
  | canonical (label : RoundUnionChild.Λ)
  deriving Fintype

private abbrev RoundUnionRegister := Option RoundUnionSymbol × RoundUnionChild.σ
private abbrev RoundUnionCode := StackMachineTag.Program (Fin 13) RoundUnionSymbol ForestRoundUnionLabel RoundUnionRegister
private def roundUnionRegister (seen : Option RoundUnionSymbol) : RoundUnionRegister :=
  (seen,RoundUnionChild.initialState)
private def roundUnionInitial := roundUnionRegister none
private def roundUnionEntry : ForestRoundUnionLabel := .canonical RoundUnionChild.main
private def roundUnionSlots : Fin 12 ↪ Fin 13 := Fin.castLEEmb (by decide)

private def roundUnionTag : StackMachineTag SteinerUnaryCappedRowsSymbol RoundUnionSymbol RoundUnionChild.Λ
    ForestRoundUnionLabel RoundUnionChild.σ RoundUnionRegister where
  writeSymbol := roundUnionWire
  readSymbol
    | .inr (.inl (.inr (.inr atom))) => some atom
    | _ => none
  writeRegister r := (none,r)
  readRegister := Prod.snd
  writeLabel := .canonical
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def roundUnionMove (source destination : Fin 13) (apart : source ≠ destination)
    (delimiter : Option RoundUnionSymbol) (part : ForestRoundUnionMove) (after : ForestRoundUnionLabel) :
    StackPrefixMove (Fin 13) RoundUnionSymbol ForestRoundUnionLabel RoundUnionRegister where
  source := source
  destination := destination
  apart := apart
  delimiter := delimiter
  insert := []
  again := .move part
  after := some after
  initial := roundUnionInitial
  record := roundUnionRegister
  read := Prod.fst
  read_record _ := rfl

private def roundUnionPart : ForestRoundUnionMove → StackPrefixMove (Fin 13) RoundUnionSymbol ForestRoundUnionLabel RoundUnionRegister
  | .prior => roundUnionMove 0 12 (by decide) (some roundUnionBoundary) .prior .beginCurrent
  | .current => roundUnionMove 0 12 (by decide) none .current (.move .feed)
  | .feed => roundUnionMove 12 5 (by decide) none .feed roundUnionEntry

private def roundUnionNext (label : ForestRoundUnionLabel) : RoundUnionCode :=
  load (fun _ => roundUnionInitial) (goto fun _ => label)
private def roundUnionProgram : ForestRoundUnionLabel → RoundUnionCode
  | .beginPrior => pop 0 (fun _ => roundUnionRegister) (roundUnionNext (.move .prior))
  | .beginCurrent => pop 0 (fun _ => roundUnionRegister) (roundUnionNext .skipCount)
  | .skipCount => pop 0 (fun _ => roundUnionRegister) <|
      branch (fun r => decide (r.1 = some roundUnionEnd))
        (roundUnionNext (.move .current)) (roundUnionNext .skipCount)
  | .move part => (roundUnionPart part).code
  | .canonical label => StackIndexEmbedding.statement roundUnionSlots
      (roundUnionTag.returningStatement .mark (RoundUnionChild.m label))
  | .mark => push 0 (fun _ => roundUnionFinished) (load (fun _ => roundUnionInitial) halt)

/-- Retain the original count, concatenate the two arc streams, and normalize their union. -/
abbrev steinerUnaryForestRoundGraphUnionMachine : FinTM2 where
  K := Fin 13
  k₀ := 0
  k₁ := 0
  Γ _ := RoundUnionSymbol
  Λ := ForestRoundUnionLabel
  σ := RoundUnionRegister
  m := roundUnionProgram
  main := .beginPrior
  initialState := roundUnionInitial

/-- Only linear transfer work surrounds the existing native graph normalizer. -/
noncomputable def steinerUnaryForestRoundGraphUnionClock : Polynomial ℕ :=
  steinerUnaryCanonicalGraphWordClock+Polynomial.C 2*Polynomial.X+Polynomial.C 3

private abbrev RoundUnionHost := steinerUnaryForestRoundGraphUnionMachine
private def roundUnionTapes (live worker held : List RoundUnionSymbol) : Fin 13 → List RoundUnionSymbol :=
  Function.update (Function.update (Function.update (fun _ => []) 12 held) 5 worker) 0 live
private def roundUnionCfg (label : Option ForestRoundUnionLabel) (live worker held : List RoundUnionSymbol) : RoundUnionHost.Cfg :=
  ⟨label,roundUnionInitial,roundUnionTapes live worker held⟩
private abbrev RoundUnionRun (a b : RoundUnionHost.Cfg) (time : ℕ) :=
  EvalsToInTime RoundUnionHost.step a (some b) time
private def roundUnionThen {a b c : RoundUnionHost.Cfg} {x y : ℕ}
    (first : RoundUnionRun a b x) (second : RoundUnionRun b c y) : RoundUnionRun a c (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ first second
private def roundUnionTick {a b : RoundUnionHost.Cfg} (one : RoundUnionHost.step a = some b) :
    RoundUnionRun a b 1 := ⟨⟨1,one⟩,le_rfl⟩

private theorem roundUnionLive (live worker held : List RoundUnionSymbol) :
    roundUnionTapes live worker held 0 = live := Function.update_self ..

private theorem roundUnionSetLive (live worker held next : List RoundUnionSymbol) :
    Function.update (roundUnionTapes live worker held) 0 next = roundUnionTapes next worker held :=
  Function.update_idem ..

private theorem roundUnionSetWorker (live worker held next : List RoundUnionSymbol) :
    Function.update (roundUnionTapes live worker held) 5 next = roundUnionTapes live next held := by
  unfold roundUnionTapes
  rw [Function.update_comm (by decide : (0 : Fin 13) ≠ 5),Function.update_idem]

private theorem roundUnionSetHeld (live worker held next : List RoundUnionSymbol) :
    Function.update (roundUnionTapes live worker held) 12 next = roundUnionTapes live worker next := by
  unfold roundUnionTapes
  rw [Function.update_comm (by decide : (0 : Fin 13) ≠ 12),Function.update_comm (by decide : (5 : Fin 13) ≠ 12),
    Function.update_idem]

private theorem roundUnionSingleton (label : Option ForestRoundUnionLabel) (word : List RoundUnionSymbol) :
    roundUnionCfg label word [] [] = ⟨label,roundUnionInitial,fun slot => if slot = 0 then word else []⟩ := by
  apply congrArg (TM2.Cfg.mk label roundUnionInitial)
  simp only [roundUnionTapes,Function.update_eq_self]
  exact funext fun slot => Function.update_apply (fun _ : Fin 13 => []) 0 word slot

private def roundUnionSavePrior (old : List SteinerUnaryCappedRowsSymbol) (current : List RoundUnionSymbol) :
    let graph := old.map roundUnionWire
    RoundUnionRun (roundUnionCfg (some .beginPrior) (roundUnionFinished::(graph++roundUnionBoundary::current)) [] [])
      (roundUnionCfg (some .beginCurrent) current [] graph.reverse) (graph.length+2) := by
  intro graph
  let live := graph++roundUnionBoundary::current
  have drop : RoundUnionRun (roundUnionCfg (some .beginPrior) (roundUnionFinished::live) [] [])
      (roundUnionCfg (some (.move .prior)) live [] []) 1 := by
    apply roundUnionTick
    apply congrArg some
    apply congrArg (TM2.Cfg.mk (some (.move .prior) : Option ForestRoundUnionLabel) roundUnionInitial)
    rw [roundUnionSetLive]
    rfl
  let part := roundUnionPart .prior
  let tapes := roundUnionTapes live [] []
  have accept (token : RoundUnionSymbol) (mem : token ∈ graph) : part.accept (some token) = true := by
    obtain ⟨atom,_,rfl⟩ := List.mem_map.mp mem
    rfl
  have scan := part.run (host := roundUnionProgram) rfl graph (roundUnionBoundary::current) tapes rfl accept rfl
  have saved : part.afterTapes graph (roundUnionBoundary::current) tapes = roundUnionTapes current [] graph.reverse := by
    change Function.update (Function.update tapes 12 ([]++graph.reverse++[])) 0 current = _
    simp only [tapes,List.nil_append,List.append_nil,roundUnionSetHeld,roundUnionSetLive]
  rw [saved] at scan
  have move : RoundUnionRun (roundUnionCfg (some (.move .prior)) live [] [])
      (roundUnionCfg (some .beginCurrent) current [] graph.reverse) (graph.length+1) := scan
  simpa only [show 1+(graph.length+1) = graph.length+2 by omega] using roundUnionThen drop move

private def roundUnionSkipHeader (n : ℕ) (rows held : List RoundUnionSymbol) :
    RoundUnionRun (roundUnionCfg (some .skipCount) (roundUnionCount n++roundUnionEnd::rows) [] held)
      (roundUnionCfg (some (.move .current)) rows [] held) (n+1) := by
  induction n with
  | zero =>
    apply roundUnionTick
    apply congrArg some
    apply congrArg (TM2.Cfg.mk (some (.move .current) : Option ForestRoundUnionLabel) roundUnionInitial)
    rw [roundUnionSetLive]
    rfl
  | succ n ih =>
    let remaining := roundUnionCount n++roundUnionEnd::rows
    let tally := roundUnionWire (.inr (some true))
    have step : RoundUnionRun (roundUnionCfg (some .skipCount) (tally::remaining) [] held)
        (roundUnionCfg (some .skipCount) remaining [] held) 1 := by
      apply roundUnionTick
      apply congrArg some
      apply congrArg (TM2.Cfg.mk (some ForestRoundUnionLabel.skipCount) roundUnionInitial)
      rw [roundUnionSetLive]
      rfl
    have header : roundUnionCount (n+1)++roundUnionEnd::rows = tally::remaining := rfl
    rw [header]
    simpa only [Nat.add_comm] using roundUnionThen step ih

private def roundUnionSaveCurrent (n : ℕ) (rows held : List RoundUnionSymbol) :
    RoundUnionRun (roundUnionCfg (some .beginCurrent) (roundUnionFinished::(roundUnionCount n++roundUnionEnd::rows)) [] held)
      (roundUnionCfg (some (.move .feed)) [] [] (rows.reverse++held)) (n+rows.length+3) := by
  let graph := roundUnionCount n++roundUnionEnd::rows
  have drop : RoundUnionRun (roundUnionCfg (some .beginCurrent) (roundUnionFinished::graph) [] held)
      (roundUnionCfg (some .skipCount) graph [] held) 1 := by
    apply roundUnionTick
    apply congrArg some
    apply congrArg (TM2.Cfg.mk (some ForestRoundUnionLabel.skipCount) roundUnionInitial)
    rw [roundUnionSetLive]
    rfl
  have skip := roundUnionSkipHeader n rows held
  let part := roundUnionPart .current
  let tapes := roundUnionTapes rows [] held
  have scan := part.runAll (host := roundUnionProgram) rfl rows tapes rfl rfl
  have saved : part.afterTapes rows [] tapes = roundUnionTapes [] [] (rows.reverse++held) := by
    change Function.update (Function.update tapes 12 ([]++rows.reverse++held)) 0 [] = _
    simp only [tapes,List.nil_append,roundUnionSetHeld,roundUnionSetLive]
  rw [saved] at scan
  have move : RoundUnionRun (roundUnionCfg (some (.move .current)) rows [] held)
      (roundUnionCfg (some (.move .feed)) [] [] (rows.reverse++held)) (rows.length+1) := scan
  simpa only [show 1+(n+1)+(rows.length+1) = n+rows.length+3 by omega] using roundUnionThen (roundUnionThen drop skip) move

private def roundUnionFeedRun (word : List RoundUnionSymbol) :
    RoundUnionRun (roundUnionCfg (some (.move .feed)) [] [] word.reverse)
      (roundUnionCfg (some roundUnionEntry) [] word []) (word.length+1) := by
  let tapes := roundUnionTapes [] [] word.reverse
  let part := roundUnionPart .feed
  have run := part.runAll (host := roundUnionProgram) rfl word.reverse tapes rfl rfl
  have fed : part.afterTapes word.reverse [] tapes = roundUnionTapes [] word [] := by
    change Function.update (Function.update tapes 5 ([]++word.reverse.reverse++[])) 12 [] = _
    simp only [tapes,List.nil_append,List.append_nil,List.reverse_reverse,roundUnionSetWorker,roundUnionSetHeld]
  rwa [fed,List.length_reverse] at run

private noncomputable def roundUnionNormalize {n : ℕ} (rows : List (Fin n × Fin n)) :
    let input := encodeSteinerUnaryGraphHopCodes rows
    let answer := encodeSteinerUnaryGraphHopCodes (steinerPresentArcQueries rows.toFinset)
    RoundUnionRun (roundUnionCfg (some roundUnionEntry) [] (input.map roundUnionWire) [])
      (roundUnionCfg none (roundUnionFinished::(answer.map roundUnionWire)) [] [])
      (steinerUnaryCanonicalGraphWordClock.eval input.length+1) := by
  intro input answer
  let extra : Fin 13 → List RoundUnionSymbol := fun _ => []
  have vacant (slot : Fin 12) : extra (roundUnionSlots slot) = [] := rfl
  have begin := StackIndexEmbedding.mountedReturn_mappedSingleton roundUnionSlots roundUnionTag .mark extra vacant
    (initList RoundUnionChild input) 5 input roundUnionEntry roundUnionInitial rfl rfl (fun _ => rfl)
  have finish := StackIndexEmbedding.mountedReturn_mappedSingleton roundUnionSlots roundUnionTag .mark extra vacant
    (haltList RoundUnionChild answer) 0 answer .mark roundUnionInitial rfl rfl (fun _ => rfl)
  have native := steinerUnaryCanonicalGraphWordMachine_run rows
  have run := StackIndexEmbedding.mountedReturn_run roundUnionSlots roundUnionTag .mark extra
    (base := RoundUnionChild.m) (host := roundUnionProgram) (fun _ => rfl) native
  rw [begin,finish,show roundUnionSlots 5 = 5 from rfl,show roundUnionSlots 0 = 0 from rfl] at run
  have start : Function.update extra 5 (input.map roundUnionTag.writeSymbol) =
      roundUnionTapes [] (input.map roundUnionWire) [] := by
    funext slot
    by_cases output : slot = 0
    · subst slot; rfl
    · simp [extra,roundUnionTag,roundUnionTapes,Function.update_apply,output]
  have stop : Function.update extra 0 (answer.map roundUnionTag.writeSymbol) =
      roundUnionTapes (answer.map roundUnionWire) [] [] := by
    simp only [extra,roundUnionTag,roundUnionTapes,Function.update_eq_self]
  rw [start,stop] at run
  have mark : RoundUnionRun (roundUnionCfg (some .mark) (answer.map roundUnionWire) [] [])
      (roundUnionCfg none (roundUnionFinished::(answer.map roundUnionWire)) [] []) 1 := by
    apply roundUnionTick
    apply congrArg some
    apply congrArg (TM2.Cfg.mk (none : Option ForestRoundUnionLabel) roundUnionInitial)
    rw [roundUnionLive,roundUnionSetLive]
  exact roundUnionThen run mark

private theorem roundUnionMono (p : Polynomial ℕ) : Monotone p.eval := by
  intro x y fits
  change p.eval x ≤ p.eval y
  rw [Polynomial.eval_eq_sum_range,Polynomial.eval_eq_sum_range]
  exact Finset.sum_le_sum fun _ _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left fits _)

/-- The native result preserves the vertex count and encodes exactly the union of the two arc sets. -/
noncomputable def steinerUnaryForestRoundGraphUnionMachine_run {n : ℕ} (prior current : Arcs (Fin n)) :
    let input := encodeSteinerForestRoundGraphUnion prior current
    TM2OutputsInTime RoundUnionHost input (some (steinerForestCanonicalRoundGraphWord (prior ∪ current)))
      (steinerUnaryForestRoundGraphUnionClock.eval input.length) := by
  intro input
  let old := steinerPresentArcQueries prior
  let new := steinerPresentArcQueries current
  let oldGraph := (encodeSteinerUnaryGraphHopCodes old).map roundUnionWire
  let freshRows := roundUnionRows new
  let raw := encodeSteinerUnaryGraphHopCodes (old++new)
  let rawWord := raw.map roundUnionWire
  let currentWord := steinerForestCanonicalRoundGraphWord current
  have inputShape : input = roundUnionFinished::(oldGraph++roundUnionBoundary::currentWord) := rfl
  have nextShape : currentWord = roundUnionFinished::(roundUnionCount n++roundUnionEnd::freshRows) := by
    change roundUnionFinished::(encodeSteinerUnaryGraphHopCodes new).map roundUnionWire = _
    rw [roundUnionInput]
  have rawShape : rawWord = oldGraph++freshRows := by
    change (encodeSteinerUnaryGraphHopCodes (old++new)).map roundUnionWire =
      (encodeSteinerUnaryGraphHopCodes old).map roundUnionWire++roundUnionRows new
    rw [roundUnionInput (old++new),roundUnionRowsAppend,roundUnionInput old]
    simp only [List.append_assoc,List.cons_append]
  have save := roundUnionSavePrior (encodeSteinerUnaryGraphHopCodes old) currentWord
  have scan := roundUnionSaveCurrent n freshRows oldGraph.reverse
  rw [← nextShape,← List.reverse_append,← rawShape] at scan
  have feed := roundUnionFeedRun rawWord
  have normalize := roundUnionNormalize (old++new)
  have arcSet : (old++new).toFinset = prior ∪ current := by
    simp only [List.toFinset_append,old,new,roundUnionArcSet]
  dsimp only at save normalize
  rw [arcSet] at normalize
  have run := roundUnionThen (roundUnionThen (roundUnionThen save scan) feed) normalize
  rw [roundUnionSingleton,roundUnionSingleton] at run
  have rawSize : raw.length = oldGraph.length+freshRows.length := by
    have len := congrArg List.length rawShape
    simpa only [rawWord,List.length_map,List.length_append] using len
  have headerSize : (roundUnionCount n).length = n := by
    simp only [roundUnionCount,encodeSteinerUnaryArcEnumerationInput,List.length_map,List.length_replicate]
  have total : input.length = oldGraph.length+n+freshRows.length+4 := by
    simp only [inputShape,nextShape,List.length_append,List.length_cons,headerSize]
    omega
  have fits := roundUnionMono steinerUnaryCanonicalGraphWordClock (show raw.length ≤ input.length by omega)
  change steinerUnaryCanonicalGraphWordClock.eval raw.length ≤ steinerUnaryCanonicalGraphWordClock.eval input.length at fits
  refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
  change oldGraph.length+2+(n+freshRows.length+3)+(rawWord.length+1)+
    (steinerUnaryCanonicalGraphWordClock.eval raw.length+1) ≤ steinerUnaryForestRoundGraphUnionClock.eval input.length
  simp only [rawWord,List.length_map,steinerUnaryForestRoundGraphUnionClock,Polynomial.eval_add,Polynomial.eval_mul,
    Polynomial.eval_C,Polynomial.eval_X]
  omega

end OnlineReachabilityPreservers
