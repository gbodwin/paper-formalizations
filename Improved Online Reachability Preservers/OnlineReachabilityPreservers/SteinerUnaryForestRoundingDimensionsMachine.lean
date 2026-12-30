import OnlineReachabilityPreservers.SteinerStackMountedReturn
import OnlineReachabilityPreservers.SteinerUnaryGraphSeedHistoryDimensionsMachine

/-! Count the exact trials, roots, tiers and histories of the original rounding schedule. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev RoundingDimensionsSymbol := SteinerUnaryCappedRowsSymbol
private def roundingDimensionsTally : RoundingDimensionsSymbol := Sum.inr (some true)
private def roundingDimensionsBoundary : RoundingDimensionsSymbol := Sum.inr none
private def roundingDimensionsTallies (n : ℕ) : List RoundingDimensionsSymbol := List.replicate n roundingDimensionsTally

/-- The enumeration counts are the histories, vertices, proposal tiers and trials in that order. -/
def encodeSteinerUnaryForestRoundingDimensions (histories vertices tiers trials : ℕ) : List SteinerUnaryCappedRowsSymbol :=
  roundingDimensionsTallies histories++roundingDimensionsBoundary::(roundingDimensionsTallies vertices++roundingDimensionsBoundary::
    (roundingDimensionsTallies tiers++roundingDimensionsBoundary::roundingDimensionsTallies trials))

/-- The original graph determines all four bounds, including the empty history. -/
def steinerUnaryForestRoundingDimensionsAnswer (h : ℕ) {n : ℕ} (graph : List (Fin n × Fin n)) : List SteinerUnaryCappedRowsSymbol :=
  encodeSteinerUnaryForestRoundingDimensions (heightLexBlockCount n h) n ((forestScale graph.toFinset h).log2+1) (earlyTrialCount (Fin n) h)

private def roundingDimensionsFactor (h : ℕ) : ℕ := 16*(h+1)^2

private theorem roundingDimensionsTrialCount (h n : ℕ) :
    earlyTrialCount (Fin n) h = roundingDimensionsFactor h*max 1 n.size := by
  rw [max_size_eq_log2_add_one]
  simp only [earlyTrialCount,Fintype.card_fin,roundingDimensionsFactor]

private abbrev RoundingDimensionsGraph (h : ℕ) := steinerUnaryGraphSeedHistoryDimensionsMachine h
private abbrev RoundingDimensionsWidth := steinerUnaryBitWidthMachine
private abbrev RoundingDimensionsGraphLabel := (RoundingDimensionsGraph 0).Λ
private abbrev RoundingDimensionsGraphRegister := (RoundingDimensionsGraph 0).σ
private instance : Fintype RoundingDimensionsGraphLabel := (RoundingDimensionsGraph 0).ΛFin
private instance : Fintype RoundingDimensionsGraphRegister := (RoundingDimensionsGraph 0).σFin
private instance : Fintype RoundingDimensionsWidth.Λ := RoundingDimensionsWidth.ΛFin
private instance : Fintype RoundingDimensionsWidth.σ := RoundingDimensionsWidth.σFin

private inductive RoundingDimensionsMove where
  | saveHistories | emitTiers | emitVertices | emitHistories
  deriving DecidableEq

private instance : Fintype RoundingDimensionsMove where
  elems := {.saveHistories,.emitTiers,.emitVertices,.emitHistories}
  complete part := by cases part <;> decide

private inductive RoundingDimensionsLabel where
  | graph (label : RoundingDimensionsGraphLabel) | width (label : RoundingDimensionsWidth.Λ) | move (part : RoundingDimensionsMove)
  | vertices | skipArcs | firstBlock | moreBlocks
  deriving Fintype

private abbrev RoundingDimensionsRegister := Option RoundingDimensionsSymbol × RoundingDimensionsGraphRegister × RoundingDimensionsWidth.σ
private abbrev RoundingDimensionsCode := StackMachineTag.Program (Fin 29) RoundingDimensionsSymbol RoundingDimensionsLabel RoundingDimensionsRegister

private def roundingDimensionsRegister (seen : Option RoundingDimensionsSymbol) : RoundingDimensionsRegister :=
  (seen,(RoundingDimensionsGraph 0).initialState,RoundingDimensionsWidth.initialState)
private def roundingDimensionsInitial := roundingDimensionsRegister none
private def roundingDimensionsGraphLabel : RoundingDimensionsLabel := .graph (RoundingDimensionsGraph 0).main
private def roundingDimensionsWidthLabel : RoundingDimensionsLabel := .width RoundingDimensionsWidth.main

private def roundingDimensionsGraphSlots : Fin 26 ↪ Fin 29 := Fin.castLEEmb (by decide)
private def roundingDimensionsWidthSlots : Fin 3 ↪ Fin 29 :=
  (Fin.castLEEmb (by decide)).trans (Equiv.swap (0 : Fin 29) 5).toEmbedding

private def roundingDimensionsGraphTag : StackMachineTag RoundingDimensionsSymbol RoundingDimensionsSymbol RoundingDimensionsGraphLabel
    RoundingDimensionsLabel RoundingDimensionsGraphRegister RoundingDimensionsRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister r := (none,r,RoundingDimensionsWidth.initialState)
  readRegister r := r.2.1
  writeLabel := .graph
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def roundingDimensionsWidthTag : StackMachineTag Bool RoundingDimensionsSymbol RoundingDimensionsWidth.Λ RoundingDimensionsLabel
    RoundingDimensionsWidth.σ RoundingDimensionsRegister where
  writeSymbol b := Sum.inr (some b)
  readSymbol token := token.getRight?.join
  writeRegister r := (none,(RoundingDimensionsGraph 0).initialState,r)
  readRegister r := r.2.2
  writeLabel := .width
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def roundingDimensionsTransfer (source dest : Fin 29) (apart : source ≠ dest) (delimiter : Option RoundingDimensionsSymbol)
    (insert : List RoundingDimensionsSymbol) (part : RoundingDimensionsMove) (next : Option RoundingDimensionsLabel) :
    StackPrefixMove (Fin 29) RoundingDimensionsSymbol RoundingDimensionsLabel RoundingDimensionsRegister where
  source := source
  destination := dest
  apart := apart
  delimiter := delimiter
  insert := insert
  again := .move part
  after := next
  initial := roundingDimensionsInitial
  record := roundingDimensionsRegister
  read := Prod.fst
  read_record _ := rfl

private def roundingDimensionsMove : RoundingDimensionsMove → StackPrefixMove (Fin 29) RoundingDimensionsSymbol RoundingDimensionsLabel RoundingDimensionsRegister
  | .saveHistories => roundingDimensionsTransfer 0 26 (by decide) (some roundingDimensionsBoundary) [] .saveHistories (some .vertices)
  | .emitTiers => roundingDimensionsTransfer 0 28 (by decide) none [roundingDimensionsBoundary] .emitTiers (some (.move .emitVertices))
  | .emitVertices => roundingDimensionsTransfer 27 28 (by decide) none [roundingDimensionsBoundary] .emitVertices (some (.move .emitHistories))
  | .emitHistories => roundingDimensionsTransfer 26 28 (by decide) none [] .emitHistories none

private def roundingDimensionsNext (label : RoundingDimensionsLabel) : RoundingDimensionsCode :=
  load (fun _ => roundingDimensionsInitial) (goto fun _ => label)

private def roundingDimensionsPushBlock : ℕ → RoundingDimensionsCode → RoundingDimensionsCode
  | 0,next => next
  | n+1,next => push 28 (fun _ => roundingDimensionsTally) (roundingDimensionsPushBlock n next)

private def roundingDimensionsFinishTrials : RoundingDimensionsCode :=
  push 28 (fun _ => roundingDimensionsBoundary) (roundingDimensionsNext (.move .emitTiers))

private def roundingDimensionsProgram (h : ℕ) : RoundingDimensionsLabel → RoundingDimensionsCode
  | .graph label => StackIndexEmbedding.statement roundingDimensionsGraphSlots
      (roundingDimensionsGraphTag.returningStatement (.move .saveHistories) ((RoundingDimensionsGraph h).m label))
  | .width label => StackIndexEmbedding.statement roundingDimensionsWidthSlots
      (roundingDimensionsWidthTag.returningStatement .firstBlock (RoundingDimensionsWidth.m label))
  | .move part => (roundingDimensionsMove part).code
  | .vertices => pop 0 (fun _ => roundingDimensionsRegister) <|
      branch (fun r => decide (r.1 = some roundingDimensionsTally))
        (push 5 (fun _ => roundingDimensionsTally) (push 27 (fun _ => roundingDimensionsTally) (roundingDimensionsNext .vertices)))
        (roundingDimensionsNext .skipArcs)
  | .skipArcs => pop 0 (fun _ => roundingDimensionsRegister) <|
      branch (fun r => decide (r.1 = some roundingDimensionsTally)) (roundingDimensionsNext .skipArcs) (roundingDimensionsNext roundingDimensionsWidthLabel)
  | .firstBlock => pop 2 (fun _ => roundingDimensionsRegister) <| roundingDimensionsPushBlock (roundingDimensionsFactor h) <|
      branch (fun r => r.1.isSome) (roundingDimensionsNext .moreBlocks) roundingDimensionsFinishTrials
  | .moreBlocks => pop 2 (fun _ => roundingDimensionsRegister) <| branch (fun r => r.1.isSome)
      (roundingDimensionsPushBlock (roundingDimensionsFactor h) (roundingDimensionsNext .moreBlocks)) roundingDimensionsFinishTrials

/-- Compute the graph dimensions, keep the vertex count and expand its binary width by the fixed trial factor. -/
abbrev steinerUnaryForestRoundingDimensionsMachine (h : ℕ) : FinTM2 where
  K := Fin 29
  k₀ := 5
  k₁ := 28
  Γ _ := RoundingDimensionsSymbol
  Λ := RoundingDimensionsLabel
  σ := RoundingDimensionsRegister
  m := roundingDimensionsProgram h
  main := roundingDimensionsGraphLabel
  initialState := roundingDimensionsInitial

private def roundingDimensionsTapes (fields : List (Fin 29 × List RoundingDimensionsSymbol)) : Fin 29 → List RoundingDimensionsSymbol :=
  fields.foldr (fun (slot,word) rest => Function.update rest slot word) (fun _ => [])

private def roundingDimensionsCfg (h : ℕ) (label : Option RoundingDimensionsLabel) (fields : List (Fin 29 × List RoundingDimensionsSymbol)) :
    (steinerUnaryForestRoundingDimensionsMachine h).Cfg := ⟨label,roundingDimensionsInitial,roundingDimensionsTapes fields⟩

private abbrev RoundingDimensionsRun {h : ℕ} (first last : (steinerUnaryForestRoundingDimensionsMachine h).Cfg) (steps : ℕ) :=
  EvalsToInTime (steinerUnaryForestRoundingDimensionsMachine h).step first (some last) steps

private def roundingDimensionsThen {h : ℕ} {a b c : (steinerUnaryForestRoundingDimensionsMachine h).Cfg} {x y : ℕ}
    (first : RoundingDimensionsRun (h := h) a b x) (last : RoundingDimensionsRun (h := h) b c y) : RoundingDimensionsRun (h := h) a c (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ first last

private def roundingDimensionsTick (h : ℕ) (label : RoundingDimensionsLabel) (next : Option RoundingDimensionsLabel)
    (before after : List (Fin 29 × List RoundingDimensionsSymbol))
    (transition : TM2.stepAux (roundingDimensionsProgram h label) roundingDimensionsInitial (roundingDimensionsTapes before) = roundingDimensionsCfg h next after) :
    RoundingDimensionsRun (h := h) (roundingDimensionsCfg h (some label) before) (roundingDimensionsCfg h next after) 1 :=
  ⟨⟨1,congrArg some transition⟩,le_rfl⟩

private noncomputable def roundingDimensionsRunGraph (h : ℕ) {n : ℕ} (graph : List (Fin n × Fin n)) :
    let raw := encodeSteinerUnaryGraphHopCodes graph
    let out := steinerUnaryGraphSeedHistoryDimensionsAnswer h graph
    RoundingDimensionsRun (h := h) (roundingDimensionsCfg h (some roundingDimensionsGraphLabel) [(5,raw)])
      (roundingDimensionsCfg h (some (.move .saveHistories)) [(0,out)]) ((steinerUnaryGraphSeedHistoryDimensionsClock h).eval raw.length) := by
  let raw := encodeSteinerUnaryGraphHopCodes graph
  let out := steinerUnaryGraphSeedHistoryDimensionsAnswer h graph
  let extra := roundingDimensionsTapes []
  let returned := RoundingDimensionsLabel.move .saveHistories
  have spare (slot : Fin 26) : extra (roundingDimensionsGraphSlots slot) = [] := rfl
  have entered := StackIndexEmbedding.mountedReturn_singleton roundingDimensionsGraphSlots roundingDimensionsGraphTag returned extra spare rfl
    (initList (RoundingDimensionsGraph h) raw) 5 raw roundingDimensionsGraphLabel roundingDimensionsInitial rfl rfl (fun _ => rfl)
  have left := StackIndexEmbedding.mountedReturn_singleton roundingDimensionsGraphSlots roundingDimensionsGraphTag returned extra spare rfl
    (haltList (RoundingDimensionsGraph h) out) 0 out returned roundingDimensionsInitial rfl rfl (fun _ => rfl)
  have child : TM2OutputsInTime (RoundingDimensionsGraph h) raw (some out) ((steinerUnaryGraphSeedHistoryDimensionsClock h).eval raw.length) :=
    steinerUnaryGraphSeedHistoryDimensionsMachine_run h graph
  have run := StackIndexEmbedding.mountedReturn_run roundingDimensionsGraphSlots roundingDimensionsGraphTag returned extra
    (base := (RoundingDimensionsGraph h).m) (host := roundingDimensionsProgram h) (fun _ => rfl) child
  rw [entered,left] at run
  exact run

private theorem roundingDimensionsTalliesReverse (n : ℕ) : (roundingDimensionsTallies n).reverse = roundingDimensionsTallies n := by
  simp only [roundingDimensionsTallies,List.reverse_replicate]

private def roundingDimensionsSaveHistories (h histories : ℕ) (tail : List RoundingDimensionsSymbol) :
    let b := roundingDimensionsTallies histories
    RoundingDimensionsRun (h := h) (roundingDimensionsCfg h (some (.move .saveHistories)) [(0,b++roundingDimensionsBoundary::tail)])
      (roundingDimensionsCfg h (some .vertices) [(0,tail),(26,b)]) (histories+1) := by
  let b := roundingDimensionsTallies histories
  let start : List (Fin 29 × List RoundingDimensionsSymbol) := [(0,b++roundingDimensionsBoundary::tail)]
  let saved : List (Fin 29 × List RoundingDimensionsSymbol) := [(0,tail),(26,b)]
  let part := roundingDimensionsMove .saveHistories
  have run := part.runUnary (host := roundingDimensionsProgram h) rfl roundingDimensionsTally histories (roundingDimensionsBoundary::tail)
    (roundingDimensionsTapes start) rfl (by decide) rfl
  have shape : part.afterTapes (List.replicate histories roundingDimensionsTally) (roundingDimensionsBoundary::tail) (roundingDimensionsTapes start) =
      roundingDimensionsTapes saved := by
    change Function.update (Function.update (roundingDimensionsTapes start) 26 ([]++b.reverse++[])) 0 tail = _
    simp only [List.nil_append,List.append_nil,show b.reverse = b from roundingDimensionsTalliesReverse histories]
    funext slot; fin_cases slot <;> rfl
  rw [shape] at run
  exact run

private def roundingDimensionsCopyVertices (h n : ℕ) (tail histories copied : List RoundingDimensionsSymbol) :
    let raw := roundingDimensionsTallies n++roundingDimensionsBoundary::tail
    let vertices := roundingDimensionsTallies n++copied
    RoundingDimensionsRun (h := h) (roundingDimensionsCfg h (some .vertices) [(0,raw),(5,copied),(26,histories),(27,copied)])
      (roundingDimensionsCfg h (some .skipArcs) [(0,tail),(5,vertices),(26,histories),(27,vertices)]) (n+1) := by
  induction n generalizing copied with
  | zero =>
    refine roundingDimensionsTick h .vertices _ _ _ ?_
    apply congrArg (TM2.Cfg.mk (some RoundingDimensionsLabel.skipArcs) roundingDimensionsInitial)
    funext slot; fin_cases slot <;> rfl
  | succ n ih =>
    let rest := roundingDimensionsTallies n++roundingDimensionsBoundary::tail
    have tick : RoundingDimensionsRun (h := h) (roundingDimensionsCfg h (some .vertices)
        [(0,roundingDimensionsTally::rest),(5,copied),(26,histories),(27,copied)])
        (roundingDimensionsCfg h (some .vertices)
          [(0,rest),(5,roundingDimensionsTally::copied),(26,histories),(27,roundingDimensionsTally::copied)]) 1 := by
      refine roundingDimensionsTick h .vertices _ _ _ ?_
      apply congrArg (TM2.Cfg.mk (some RoundingDimensionsLabel.vertices) roundingDimensionsInitial)
      funext slot; fin_cases slot <;> rfl
    have exactCount : roundingDimensionsTallies n++roundingDimensionsTally::copied = roundingDimensionsTallies (n+1)++copied := by
      simp only [roundingDimensionsTallies,List.replicate_succ',List.append_assoc,List.singleton_append]
    have run := roundingDimensionsThen tick (ih (roundingDimensionsTally::copied))
    rw [exactCount] at run
    simpa only [rest,roundingDimensionsTallies,List.replicate_succ,List.cons_append,Nat.add_comm 1] using run

private def roundingDimensionsSkipArcs (h arcs : ℕ) (tiers vertices histories : List RoundingDimensionsSymbol) :
    RoundingDimensionsRun (h := h)
      (roundingDimensionsCfg h (some .skipArcs) [(0,roundingDimensionsTallies arcs++roundingDimensionsBoundary::tiers),(5,vertices),(26,histories),(27,vertices)])
      (roundingDimensionsCfg h (some roundingDimensionsWidthLabel) [(0,tiers),(5,vertices),(26,histories),(27,vertices)]) (arcs+1) := by
  induction arcs with
  | zero =>
    refine roundingDimensionsTick h .skipArcs _ _ _ ?_
    apply congrArg (TM2.Cfg.mk (some roundingDimensionsWidthLabel) roundingDimensionsInitial)
    funext slot; fin_cases slot <;> rfl
  | succ arcs ih =>
    let rest := roundingDimensionsTallies arcs++roundingDimensionsBoundary::tiers
    have tick : RoundingDimensionsRun (h := h)
        (roundingDimensionsCfg h (some .skipArcs) [(0,roundingDimensionsTally::rest),(5,vertices),(26,histories),(27,vertices)])
        (roundingDimensionsCfg h (some .skipArcs) [(0,rest),(5,vertices),(26,histories),(27,vertices)]) 1 := by
      refine roundingDimensionsTick h .skipArcs _ _ _ ?_
      apply congrArg (TM2.Cfg.mk (some RoundingDimensionsLabel.skipArcs) roundingDimensionsInitial)
      funext slot; fin_cases slot <;> rfl
    simpa only [rest,roundingDimensionsTallies,List.replicate_succ,List.cons_append,Nat.add_comm 1] using roundingDimensionsThen tick ih

private theorem roundingDimensionsWidthWord (n : ℕ) :
    (encodeSteinerUnaryProductCount n).map roundingDimensionsWidthTag.writeSymbol = roundingDimensionsTallies n := by
  simp only [encodeSteinerUnaryProductCount,roundingDimensionsTallies,List.map_replicate]
  rfl

private noncomputable def roundingDimensionsRunWidth (h n : ℕ) (tiers histories : List RoundingDimensionsSymbol) :
    let v := roundingDimensionsTallies n
    RoundingDimensionsRun (h := h) (roundingDimensionsCfg h (some roundingDimensionsWidthLabel) [(0,tiers),(5,v),(26,histories),(27,v)])
      (roundingDimensionsCfg h (some .firstBlock) [(0,tiers),(2,roundingDimensionsTallies n.size),(26,histories),(27,v)]) (3*n+1) := by
  let raw := encodeSteinerUnaryProductCount n
  let out := encodeSteinerUnaryProductCount n.size
  let v := roundingDimensionsTallies n
  let extra := roundingDimensionsTapes [(0,tiers),(26,histories),(27,v)]
  have spare (slot : Fin 3) : extra (roundingDimensionsWidthSlots slot) = [] := by fin_cases slot <;> rfl
  have entered := StackIndexEmbedding.mountedReturn_mappedSingleton roundingDimensionsWidthSlots roundingDimensionsWidthTag .firstBlock extra spare
    (initList RoundingDimensionsWidth raw) 0 raw roundingDimensionsWidthLabel roundingDimensionsInitial rfl rfl (fun _ => rfl)
  have left := StackIndexEmbedding.mountedReturn_mappedSingleton roundingDimensionsWidthSlots roundingDimensionsWidthTag .firstBlock extra spare
    (haltList RoundingDimensionsWidth out) 2 out .firstBlock roundingDimensionsInitial rfl rfl (fun _ => rfl)
  have child : TM2OutputsInTime RoundingDimensionsWidth raw (some out) (3*n+1) := steinerUnaryBitWidthMachine_run n
  have run := StackIndexEmbedding.mountedReturn_run roundingDimensionsWidthSlots roundingDimensionsWidthTag .firstBlock extra
    (base := RoundingDimensionsWidth.m) (host := roundingDimensionsProgram h) (fun _ => rfl) child
  rw [entered,left,show raw.map roundingDimensionsWidthTag.writeSymbol = v from roundingDimensionsWidthWord n,
    show out.map roundingDimensionsWidthTag.writeSymbol = roundingDimensionsTallies n.size from roundingDimensionsWidthWord n.size] at run
  have first : Function.update extra (roundingDimensionsWidthSlots 0) v = roundingDimensionsTapes [(0,tiers),(5,v),(26,histories),(27,v)] := by
    funext slot; fin_cases slot <;> rfl
  have last : Function.update extra (roundingDimensionsWidthSlots 2) (roundingDimensionsTallies n.size) =
      roundingDimensionsTapes [(0,tiers),(2,roundingDimensionsTallies n.size),(26,histories),(27,v)] := by
    funext slot; fin_cases slot <;> rfl
  rw [first,last] at run
  exact run

private theorem roundingDimensionsTalliesAdd (a b : ℕ) :
    roundingDimensionsTallies a++roundingDimensionsTallies b = roundingDimensionsTallies (a+b) := by
  simp only [roundingDimensionsTallies,List.replicate_add]

private theorem roundingDimensionsPushBlock_run (count : ℕ) (next : RoundingDimensionsCode) (r : RoundingDimensionsRegister)
    (tapes : Fin 29 → List RoundingDimensionsSymbol) :
    TM2.stepAux (roundingDimensionsPushBlock count next) r tapes = TM2.stepAux next r
      (Function.update tapes 28 (roundingDimensionsTallies count++tapes 28)) := by
  induction count generalizing tapes with
  | zero => simp only [roundingDimensionsPushBlock,roundingDimensionsTallies,List.replicate_zero,List.nil_append,Function.update_eq_self]
  | succ count ih =>
    rw [roundingDimensionsPushBlock,TM2.stepAux,ih,Function.update_self,Function.update_idem]
    simp only [roundingDimensionsTallies,List.replicate_succ',List.append_assoc,List.singleton_append]

private def roundingDimensionsAddBlock (h bits accumulated : ℕ) (first : Bool) (tiers histories vertices : List RoundingDimensionsSymbol) :
    let before := [(0,tiers),(2,roundingDimensionsTally::roundingDimensionsTallies bits),(26,histories),
      (27,vertices),(28,roundingDimensionsTallies accumulated)]
    let after := [(0,tiers),(2,roundingDimensionsTallies bits),(26,histories),(27,vertices),
      (28,roundingDimensionsTallies (roundingDimensionsFactor h+accumulated))]
    RoundingDimensionsRun (h := h) (roundingDimensionsCfg h (some (if first then .firstBlock else .moreBlocks)) before)
      (roundingDimensionsCfg h (some .moreBlocks) after) 1 := by
  let before : List (Fin 29 × List RoundingDimensionsSymbol) := [(0,tiers),(2,roundingDimensionsTally::roundingDimensionsTallies bits),
    (26,histories),(27,vertices),(28,roundingDimensionsTallies accumulated)]
  let popped := Function.update (roundingDimensionsTapes before) 2 (roundingDimensionsTallies bits)
  have archive : popped 28 = roundingDimensionsTallies accumulated := rfl
  have shape : Function.update popped 28 (roundingDimensionsTallies (roundingDimensionsFactor h+accumulated)) =
      roundingDimensionsTapes [(0,tiers),(2,roundingDimensionsTallies bits),(26,histories),(27,vertices),
        (28,roundingDimensionsTallies (roundingDimensionsFactor h+accumulated))] := by
    funext slot; fin_cases slot <;> rfl
  cases first <;> refine roundingDimensionsTick h _ _ _ _ ?_
  · change TM2.stepAux (roundingDimensionsPushBlock (roundingDimensionsFactor h) (roundingDimensionsNext .moreBlocks))
      (roundingDimensionsRegister (some roundingDimensionsTally)) popped = _
    rw [roundingDimensionsPushBlock_run,archive,roundingDimensionsTalliesAdd,shape]
    rfl
  · change TM2.stepAux (roundingDimensionsPushBlock (roundingDimensionsFactor h) (branch (fun r => r.1.isSome)
      (roundingDimensionsNext .moreBlocks) roundingDimensionsFinishTrials)) (roundingDimensionsRegister (some roundingDimensionsTally)) popped = _
    rw [roundingDimensionsPushBlock_run,archive,roundingDimensionsTalliesAdd,shape]
    rfl

private def roundingDimensionsMore (h bits accumulated : ℕ) (tiers histories vertices : List RoundingDimensionsSymbol) :
    let out := roundingDimensionsBoundary::roundingDimensionsTallies (roundingDimensionsFactor h*bits+accumulated)
    RoundingDimensionsRun (h := h)
      (roundingDimensionsCfg h (some .moreBlocks) [(0,tiers),(2,roundingDimensionsTallies bits),(26,histories),(27,vertices),
        (28,roundingDimensionsTallies accumulated)])
      (roundingDimensionsCfg h (some (.move .emitTiers)) [(0,tiers),(26,histories),(27,vertices),(28,out)]) (bits+1) := by
  induction bits generalizing accumulated with
  | zero =>
    refine roundingDimensionsTick h .moreBlocks _ _ _ ?_
    simp only [Nat.mul_zero,Nat.zero_add]
    apply congrArg (TM2.Cfg.mk (some (RoundingDimensionsLabel.move .emitTiers)) roundingDimensionsInitial)
    funext slot; fin_cases slot <;> rfl
  | succ bits ih =>
    have run := roundingDimensionsThen (roundingDimensionsAddBlock h bits accumulated false tiers histories vertices)
      (ih (roundingDimensionsFactor h+accumulated))
    simpa only [roundingDimensionsTallies,List.replicate_succ,Nat.mul_succ,Nat.add_assoc,Nat.add_comm 1,Bool.false_eq_true,ite_false] using run

private def roundingDimensionsTrials (h bits : ℕ) (tiers histories vertices : List RoundingDimensionsSymbol) :
    let out := roundingDimensionsBoundary::roundingDimensionsTallies (roundingDimensionsFactor h*max 1 bits)
    RoundingDimensionsRun (h := h)
      (roundingDimensionsCfg h (some .firstBlock) [(0,tiers),(2,roundingDimensionsTallies bits),(26,histories),(27,vertices)])
      (roundingDimensionsCfg h (some (.move .emitTiers)) [(0,tiers),(26,histories),(27,vertices),(28,out)]) (bits+2) := by
  cases bits with
  | zero =>
    let start : List (Fin 29 × List RoundingDimensionsSymbol) := [(0,tiers),(2,[]),(26,histories),(27,vertices)]
    let popped := Function.update (roundingDimensionsTapes start) 2 []
    have empty : popped 28 = [] := rfl
    have shape : Function.update (Function.update popped 28 (roundingDimensionsTallies (roundingDimensionsFactor h))) 28
        (roundingDimensionsBoundary::roundingDimensionsTallies (roundingDimensionsFactor h)) =
        roundingDimensionsTapes [(0,tiers),(26,histories),(27,vertices),
          (28,roundingDimensionsBoundary::roundingDimensionsTallies (roundingDimensionsFactor h))] := by
      funext slot; fin_cases slot <;> rfl
    have once : RoundingDimensionsRun (h := h) (roundingDimensionsCfg h (some .firstBlock) start)
        (roundingDimensionsCfg h (some (.move .emitTiers)) [(0,tiers),(26,histories),(27,vertices),
          (28,roundingDimensionsBoundary::roundingDimensionsTallies (roundingDimensionsFactor h))]) 1 := by
      refine roundingDimensionsTick h .firstBlock _ start _ ?_
      change TM2.stepAux (roundingDimensionsPushBlock (roundingDimensionsFactor h) (branch (fun r => r.1.isSome)
        (roundingDimensionsNext .moreBlocks) roundingDimensionsFinishTrials)) (roundingDimensionsRegister none) popped = _
      rw [roundingDimensionsPushBlock_run,empty,List.append_nil]
      change TM2.Cfg.mk (some (RoundingDimensionsLabel.move .emitTiers)) roundingDimensionsInitial
        (Function.update (Function.update popped 28 (roundingDimensionsTallies (roundingDimensionsFactor h))) 28
          (roundingDimensionsBoundary::roundingDimensionsTallies (roundingDimensionsFactor h))) = _
      rw [shape]
      rfl
    simp only [max_eq_left (Nat.zero_le 1),Nat.mul_one]
    exact ⟨once.toEvalsTo,once.steps_le_m.trans (by decide)⟩
  | succ bits =>
    have one := roundingDimensionsAddBlock h bits 0 true tiers histories vertices
    have clean : roundingDimensionsTapes [(0,tiers),(2,roundingDimensionsTally::roundingDimensionsTallies bits),(26,histories),(27,vertices),
        (28,roundingDimensionsTallies 0)] = roundingDimensionsTapes [(0,tiers),(2,roundingDimensionsTallies (bits+1)),(26,histories),(27,vertices)] := by
      funext slot; fin_cases slot <;> rfl
    dsimp only at one
    change RoundingDimensionsRun (h := h) (TM2.Cfg.mk (some .firstBlock) roundingDimensionsInitial _) _ _ at one
    rw [clean] at one
    have run := roundingDimensionsThen one (roundingDimensionsMore h bits (roundingDimensionsFactor h) tiers histories vertices)
    simp only [Nat.max_eq_right (Nat.succ_pos bits),Nat.mul_succ,Nat.add_comm 1, Nat.add_assoc] at run ⊢
    exact ⟨run.toEvalsTo,run.steps_le_m.trans (by omega)⟩

private def roundingDimensionsMoveAll (h : ℕ) (phase : RoundingDimensionsMove) (word : List RoundingDimensionsSymbol)
    (before after : List (Fin 29 × List RoundingDimensionsSymbol)) (delimiter : (roundingDimensionsMove phase).delimiter = none)
    (input : roundingDimensionsTapes before (roundingDimensionsMove phase).source = word)
    (shape : (roundingDimensionsMove phase).afterTapes word [] (roundingDimensionsTapes before) = roundingDimensionsTapes after) :
    RoundingDimensionsRun (h := h) (roundingDimensionsCfg h (some (.move phase)) before) (roundingDimensionsCfg h (roundingDimensionsMove phase).after after)
      (word.length+1) := by
  let part := roundingDimensionsMove phase
  have label : part.again = .move phase := by cases phase <;> rfl
  have initial : part.initial = roundingDimensionsInitial := by cases phase <;> rfl
  have on : roundingDimensionsProgram h part.again = part.code := by rw [label]; rfl
  have run := part.runAll (host := roundingDimensionsProgram h) on word (roundingDimensionsTapes before) input delimiter
  rw [label,initial,show part.afterTapes _ _ _ = _ from shape] at run
  exact run

private def roundingDimensionsEmit (h histories vertices tiers trials : ℕ) :
    let b := roundingDimensionsTallies histories
    let n := roundingDimensionsTallies vertices
    let w := roundingDimensionsTallies tiers
    let t := roundingDimensionsTallies trials
    let out := encodeSteinerUnaryForestRoundingDimensions histories vertices tiers trials
    RoundingDimensionsRun (h := h) (roundingDimensionsCfg h (some (.move .emitTiers)) [(0,w),(26,b),(27,n),(28,roundingDimensionsBoundary::t)])
      (roundingDimensionsCfg h none [(28,out)]) (tiers+vertices+histories+3) := by
  let b := roundingDimensionsTallies histories
  let n := roundingDimensionsTallies vertices
  let w := roundingDimensionsTallies tiers
  let t := roundingDimensionsTallies trials
  let start : List (Fin 29 × List RoundingDimensionsSymbol) := [(0,w),(26,b),(27,n),(28,roundingDimensionsBoundary::t)]
  let widened := roundingDimensionsBoundary::(w++roundingDimensionsBoundary::t)
  let counted := roundingDimensionsBoundary::(n++widened)
  let wide : List (Fin 29 × List RoundingDimensionsSymbol) := [(26,b),(27,n),(28,widened)]
  let countedTapes : List (Fin 29 × List RoundingDimensionsSymbol) := [(26,b),(28,counted)]
  let final : List (Fin 29 × List RoundingDimensionsSymbol) := [(28,encodeSteinerUnaryForestRoundingDimensions histories vertices tiers trials)]
  have width := roundingDimensionsMoveAll h .emitTiers w start wide rfl rfl (by
    change Function.update (Function.update (roundingDimensionsTapes start) 28 ([roundingDimensionsBoundary]++w.reverse++roundingDimensionsBoundary::t)) 0 [] = _
    simp only [List.singleton_append,show w.reverse = w from roundingDimensionsTalliesReverse tiers]
    funext slot; fin_cases slot <;> rfl)
  have count := roundingDimensionsMoveAll h .emitVertices n wide countedTapes rfl rfl (by
    change Function.update (Function.update (roundingDimensionsTapes wide) 28 ([roundingDimensionsBoundary]++n.reverse++widened)) 27 [] = _
    simp only [List.singleton_append,show n.reverse = n from roundingDimensionsTalliesReverse vertices]
    funext slot; fin_cases slot <;> rfl)
  have hist := roundingDimensionsMoveAll h .emitHistories b countedTapes final rfl rfl (by
    change Function.update (Function.update (roundingDimensionsTapes countedTapes) 28 ([]++b.reverse++counted)) 26 [] = _
    simp only [List.nil_append,show b.reverse = b from roundingDimensionsTalliesReverse histories]
    funext slot; fin_cases slot <;> rfl)
  have run := roundingDimensionsThen (roundingDimensionsThen width count) hist
  refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
  simp only [w,n,b,roundingDimensionsTallies,List.length_replicate]
  omega

private theorem roundingDimensionsInputFrameLength (h : ℕ) {n : ℕ} (graph : List (Fin n × Fin n)) :
    (steinerUnaryGraphSeedHistoryDimensionsAnswer h graph).length =
      heightLexBlockCount n h+n+graph.toFinset.card+(forestScale graph.toFinset h).log2+1+3 := by
  rw [steinerUnaryGraphSeedHistoryDimensionsAnswer_fields]
  change (encodeSteinerUnaryForestRoundingDimensions (heightLexBlockCount n h) n graph.toFinset.card ((forestScale graph.toFinset h).log2+1)).length = _
  simp only [encodeSteinerUnaryForestRoundingDimensions,roundingDimensionsTallies,List.length_append,List.length_cons,List.length_replicate]
  omega

private noncomputable def roundingDimensionsReframe (h : ℕ) {n : ℕ} (graph : List (Fin n × Fin n)) :
    let frame := steinerUnaryGraphSeedHistoryDimensionsAnswer h graph
    RoundingDimensionsRun (h := h) (roundingDimensionsCfg h (some (.move .saveHistories)) [(0,frame)])
      (roundingDimensionsCfg h none [(28,steinerUnaryForestRoundingDimensionsAnswer h graph)]) (7*frame.length+10) := by
  let B := heightLexBlockCount n h
  let m := graph.toFinset.card
  let W := (forestScale graph.toFinset h).log2+1
  let T := earlyTrialCount (Fin n) h
  let b := roundingDimensionsTallies B
  let v := roundingDimensionsTallies n
  let w := roundingDimensionsTallies W
  let body := roundingDimensionsTallies m++roundingDimensionsBoundary::w
  let vertices := v++roundingDimensionsBoundary::body
  let frame := steinerUnaryGraphSeedHistoryDimensionsAnswer h graph
  have entry : frame = b++roundingDimensionsBoundary::vertices := steinerUnaryGraphSeedHistoryDimensionsAnswer_fields h graph
  have histories := roundingDimensionsSaveHistories h B vertices
  change RoundingDimensionsRun (h := h) (roundingDimensionsCfg h (some (.move .saveHistories)) [(0,b++roundingDimensionsBoundary::vertices)]) _ _ at histories
  rw [← entry] at histories
  have copy := roundingDimensionsCopyVertices h n body b []
  simp only [List.append_nil] at copy
  have vertexTape : roundingDimensionsCfg h (some .vertices) [(0,vertices),(26,b)] =
      roundingDimensionsCfg h (some .vertices) [(0,vertices),(5,[]),(26,b),(27,[])] := by
    apply congrArg (TM2.Cfg.mk (some RoundingDimensionsLabel.vertices) roundingDimensionsInitial)
    funext slot; fin_cases slot <;> rfl
  change RoundingDimensionsRun (h := h) (roundingDimensionsCfg h (some .vertices) [(0,vertices),(5,[]),(26,b),(27,[])]) _ _ at copy
  rw [← vertexTape] at copy
  have skipped := roundingDimensionsSkipArcs h m w v b
  have measure := roundingDimensionsRunWidth h n w b
  have trials := roundingDimensionsTrials h n.size w b v
  dsimp only at trials
  rw [← roundingDimensionsTrialCount] at trials
  have finish := roundingDimensionsEmit h B n W T
  have run := roundingDimensionsThen (roundingDimensionsThen (roundingDimensionsThen (roundingDimensionsThen
    (roundingDimensionsThen histories copy) skipped) measure) trials) finish
  have frameSize : frame.length = B+n+m+W+3 := by
    have size := roundingDimensionsInputFrameLength h graph
    change frame.length = B+n+m+(forestScale graph.toFinset h).log2+1+3 at size
    change frame.length = B+n+m+((forestScale graph.toFinset h).log2+1)+3
    omega
  have sizeBits : n.size ≤ n := Nat.size_le.mpr (Nat.lt_two_pow_self (n := n))
  refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
  change B+1+(n+1)+(m+1)+(3*n+1)+(n.size+2)+(W+n+B+3) ≤ 7*frame.length+10
  omega

/-- The mounted graph preprocessing and the enumeration header use a polynomial clock at fixed height. -/
noncomputable def steinerUnaryForestRoundingDimensionsClock (h : ℕ) : Polynomial ℕ :=
  steinerUnaryGraphSeedHistoryDimensionsClock h+Polynomial.C 7*steinerUnaryGraphSeedHistoryDimensionsFrame h+Polynomial.C 10

noncomputable def steinerUnaryForestRoundingDimensionsMachine_run (h : ℕ) {n : ℕ} (graph : List (Fin n × Fin n)) :
    let raw := encodeSteinerUnaryGraphHopCodes graph
    let out := steinerUnaryForestRoundingDimensionsAnswer h graph
    TM2OutputsInTime (steinerUnaryForestRoundingDimensionsMachine h) raw (some out)
      ((steinerUnaryForestRoundingDimensionsClock h).eval raw.length) := by
  let raw := encodeSteinerUnaryGraphHopCodes graph
  let out := steinerUnaryForestRoundingDimensionsAnswer h graph
  let frame := steinerUnaryGraphSeedHistoryDimensionsAnswer h graph
  have run := roundingDimensionsThen (roundingDimensionsRunGraph h graph) (roundingDimensionsReframe h graph)
  have init : roundingDimensionsCfg h (some roundingDimensionsGraphLabel) [(5,raw)] = initList (steinerUnaryForestRoundingDimensionsMachine h) raw := by
    apply congrArg (TM2.Cfg.mk (some roundingDimensionsGraphLabel) roundingDimensionsInitial)
    funext slot; fin_cases slot <;> rfl
  have halt : roundingDimensionsCfg h none [(28,out)] = haltList (steinerUnaryForestRoundingDimensionsMachine h) out := by
    apply congrArg (TM2.Cfg.mk none roundingDimensionsInitial)
    funext slot; fin_cases slot <;> rfl
  change RoundingDimensionsRun (h := h) (roundingDimensionsCfg h (some roundingDimensionsGraphLabel) [(5,raw)])
    (roundingDimensionsCfg h none [(28,out)]) _ at run
  rw [init,halt] at run
  have len : frame.length ≤ (steinerUnaryGraphSeedHistoryDimensionsFrame h).eval raw.length := steinerUnaryGraphSeedHistoryDimensionsAnswer_length_le h graph
  refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
  change (steinerUnaryGraphSeedHistoryDimensionsClock h).eval raw.length+(7*frame.length+10) ≤
    (steinerUnaryForestRoundingDimensionsClock h).eval raw.length
  simp only [steinerUnaryForestRoundingDimensionsClock,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C]
  omega

noncomputable def steinerUnaryForestRoundingDimensionsMachine_polytime (h : ℕ) :
    TM2ComputableInPolyTime (fun input : Σ n : ℕ, List (Fin n × Fin n) => encodeSteinerUnaryGraphHopCodes input.2)
      id (fun input => steinerUnaryForestRoundingDimensionsAnswer h input.2) where
  tm := steinerUnaryForestRoundingDimensionsMachine h
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time := steinerUnaryForestRoundingDimensionsClock h
  outputsFun input := by
    simpa only [Equiv.refl,id_eq,List.map_id_fun] using steinerUnaryForestRoundingDimensionsMachine_run h input.2

noncomputable def steinerUnaryForestRoundingDimensionsFrame (h : ℕ) : Polynomial ℕ :=
  Polynomial.C (roundingDimensionsFactor h+1)*steinerUnaryGraphSeedHistoryDimensionsFrame h+Polynomial.C (roundingDimensionsFactor h)

theorem steinerUnaryForestRoundingDimensionsAnswer_length_le (h : ℕ) {n : ℕ} (graph : List (Fin n × Fin n)) :
    (steinerUnaryForestRoundingDimensionsAnswer h graph).length ≤
      (steinerUnaryForestRoundingDimensionsFrame h).eval (encodeSteinerUnaryGraphHopCodes graph).length := by
  let D := (steinerUnaryGraphSeedHistoryDimensionsFrame h).eval (encodeSteinerUnaryGraphHopCodes graph).length
  let K := roundingDimensionsFactor h
  have norm := roundingDimensionsInputFrameLength h graph
  have dimension : (steinerUnaryGraphSeedHistoryDimensionsAnswer h graph).length ≤ D := steinerUnaryGraphSeedHistoryDimensionsAnswer_length_le h graph
  have sizeBits : n.size ≤ n := Nat.size_le.mpr (Nat.lt_two_pow_self (n := n))
  have maxBits : max 1 n.size ≤ D+1 := max_le (by omega) (by omega)
  have counts : heightLexBlockCount n h+n+((forestScale graph.toFinset h).log2+1)+3 ≤ D := by omega
  have trials : earlyTrialCount (Fin n) h ≤ K*D+K := by
    rw [roundingDimensionsTrialCount,← Nat.mul_succ]
    exact Nat.mul_le_mul_left K maxBits
  simp only [steinerUnaryForestRoundingDimensionsFrame,steinerUnaryForestRoundingDimensionsAnswer,encodeSteinerUnaryForestRoundingDimensions,
    roundingDimensionsTallies,List.length_append,List.length_cons,List.length_replicate,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C]
  change _ ≤ (K+1)*D+K
  rw [Nat.add_mul,Nat.one_mul]
  omega

end OnlineReachabilityPreservers
