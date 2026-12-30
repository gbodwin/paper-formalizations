import OnlineReachabilityPreservers.SteinerUnaryOriginalPrefixReadyMachine
import OnlineReachabilityPreservers.SteinerUnaryOriginalLateWorkers
import OnlineReachabilityPreservers.SteinerStackWordClone

/-! Select and serialize the graph from the actual early and late response tapes. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev GraphSelectionEarly := SteinerForestScheduledLegEndpointSymbol
private abbrev GraphSelectionLate := SteinerThinTraceSymbol
private abbrev GraphSelectionSymbol := GraphSelectionEarly ⊕ GraphSelectionLate
private abbrev GraphSelectionWord := List GraphSelectionSymbol
private abbrev GraphSelectionPorts := Fin 9
private abbrev GraphSelectionTapes := GraphSelectionPorts → GraphSelectionWord

private instance : DecidableEq GraphSelectionEarly := steinerOriginalPrefixArchiveDecidableEq
private instance : DecidableEq GraphSelectionLate :=
  inferInstanceAs (DecidableEq (Unit ⊕ (Unit ⊕ (Bool ⊕ (Bool ⊕ Option Bool)))))
private instance : Fintype GraphSelectionEarly := (steinerUnaryForestOriginalRoutedEarlyReplayMachine 0).Γk₀Fin
private instance : Fintype GraphSelectionLate := (steinerUnaryOriginalLateWorkersMachine 0).Γk₀Fin

private abbrev GraphSelectionClone := steinerStackWordClone GraphSelectionSymbol
private instance : Fintype GraphSelectionClone.Λ := GraphSelectionClone.ΛFin

private inductive GraphSelectionPart where
  | thin | hub | early
  deriving DecidableEq

private instance : Fintype GraphSelectionPart where
  elems := {.thin,.hub,.early}
  complete part := by cases part <;> decide

private inductive GraphSelectionLabel where
  | select | original | forwardOriginal
  | copy (part : GraphSelectionPart) (stage : GraphSelectionClone.Λ)
  | finish
  deriving Fintype

private abbrev GraphSelectionRegister := Option GraphSelectionSymbol
private abbrev GraphSelectionCode :=
  StackMachineTag.Program GraphSelectionPorts GraphSelectionSymbol GraphSelectionLabel GraphSelectionRegister

/-- Accepted sampling is identified by the exact status atom emitted by the late worker. -/
def steinerOriginalPrefixGraphReadyMarker : GraphSelectionSymbol := Sum.inr (Sum.inr (steinerLateSeedStatusTag .ready))
private def graphSelectionRawDivider : GraphSelectionSymbol := Sum.inr (Sum.inr (Sum.inr (Sum.inl false)))

/-- This outer marker introduces the original graph in the fallback output. -/
def steinerOriginalPrefixGraphFallbackMarker : GraphSelectionSymbol := Sum.inr (Sum.inl ())

private def graphSelectionInput : GraphSelectionPart → GraphSelectionPorts
  | .thin => 5
  | .hub => 4
  | .early => 3

private def graphSelectionCloneSlots (part : GraphSelectionPart) : Fin 4 ↪ GraphSelectionPorts where
  toFun := ![graphSelectionInput part,6,7,8]
  inj' := by
    intro a b same
    cases part <;> fin_cases a <;> fin_cases b <;> first | rfl | contradiction

private def graphSelectionCloneTag (part : GraphSelectionPart) :
    StackMachineTag GraphSelectionSymbol GraphSelectionSymbol GraphSelectionClone.Λ GraphSelectionLabel
      GraphSelectionRegister GraphSelectionRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister := id
  readRegister := id
  writeLabel := .copy part
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def graphSelectionCopyEntry (part : GraphSelectionPart) : GraphSelectionLabel := .copy part GraphSelectionClone.main
private def graphSelectionAfter : GraphSelectionPart → GraphSelectionLabel
  | .thin => graphSelectionCopyEntry .hub
  | .hub => graphSelectionCopyEntry .early
  | .early => .finish

private def graphSelectionGoto (stage : GraphSelectionLabel) : GraphSelectionCode :=
  load (fun _ => none) (goto fun _ => stage)

private def graphSelectionOriginal : StackPrefixMove GraphSelectionPorts GraphSelectionSymbol GraphSelectionLabel GraphSelectionRegister where
  source := 2
  destination := 6
  apart := by decide
  delimiter := some graphSelectionRawDivider
  insert := []
  again := .original
  after := some .forwardOriginal
  initial := none
  record := id
  read := id
  read_record _ := rfl

private def graphSelectionForward : StackPrefixMove GraphSelectionPorts GraphSelectionSymbol GraphSelectionLabel GraphSelectionRegister where
  source := 6
  destination := 8
  apart := by decide
  delimiter := none
  insert := [steinerOriginalPrefixGraphFallbackMarker]
  again := .forwardOriginal
  after := none
  initial := none
  record := id
  read := id
  read_record _ := rfl

private def graphSelectionProgram : GraphSelectionLabel → GraphSelectionCode
  | .select => peek 0 (fun _ seen => seen) <|
      branch (fun seen => decide (seen=some steinerOriginalPrefixGraphReadyMarker))
        (peek 1 (fun _ miss => miss) <|
          branch Option.isSome (graphSelectionGoto .original) (graphSelectionGoto (graphSelectionCopyEntry .thin)))
        (graphSelectionGoto (graphSelectionCopyEntry .early))
  | .original => graphSelectionOriginal.code
  | .forwardOriginal => graphSelectionForward.code
  | .copy part stage => StackIndexEmbedding.statement (graphSelectionCloneSlots part)
      ((graphSelectionCloneTag part).returningStatement (graphSelectionAfter part) (GraphSelectionClone.m stage))
  | .finish => halt

/-- An exhausted seed uses the early fallback. A missed thick request copies the original graph field.
Otherwise the final early frame and both directed late purchase streams are concatenated. -/
abbrev steinerUnaryOriginalPrefixGraphSelectionMachine : FinTM2 where
  K := GraphSelectionPorts
  k₀ := 0
  k₁ := 8
  Γ _ := GraphSelectionSymbol
  Λ := GraphSelectionLabel
  σ := GraphSelectionRegister
  main := .select
  initialState := none
  m := graphSelectionProgram

private abbrev GraphSelectionHost := steinerUnaryOriginalPrefixGraphSelectionMachine
private abbrev GraphSelectionRun (first last : GraphSelectionHost.Cfg) (ticks : ℕ) :=
  EvalsToInTime GraphSelectionHost.step first (some last) ticks

private def graphSelectionTable (status marks raw early hub thin reverse scratch out : GraphSelectionWord) : GraphSelectionTapes :=
  ![status,marks,raw,early,hub,thin,reverse,scratch,out]

private def graphSelectionCfg (stage : Option GraphSelectionLabel) (tapes : GraphSelectionTapes) : GraphSelectionHost.Cfg :=
  ⟨stage,none,tapes⟩

/-- The selector reads the live phase responses without making a second copy of the seed. -/
def steinerUnaryOriginalPrefixGraphSelectionStart (status marks raw early hub thin : GraphSelectionWord) : GraphSelectionHost.Cfg :=
  graphSelectionCfg (some .select) (graphSelectionTable status marks raw early hub thin [] [] [])

/-- The native returned graph is one output word, with the original graph selected only on a missed thick request. -/
def steinerUnaryOriginalPrefixGraphSelectionHalted (status marks raw early hub thin out : GraphSelectionWord) : GraphSelectionHost.Cfg :=
  graphSelectionCfg none (graphSelectionTable status marks raw early hub thin [] [] out)

private def graphSelectionThen {first middle last : GraphSelectionHost.Cfg} {x y : ℕ}
    (before : GraphSelectionRun first middle x) (after : GraphSelectionRun middle last y) :
    GraphSelectionRun first last (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ before after

/-- The original graph field is a fixed unary encoding independent of the original tape suffix. -/
def steinerOriginalPrefixGraphOriginalWord {n : ℕ} (graph : List (Fin n × Fin n)) : GraphSelectionWord :=
  (encodeSteinerUnaryGraphHopCodes graph).map fun atom => Sum.inr (Sum.inr (Sum.inr (Sum.inr atom)))

/-- The actual source graph and seed input separates at the first raw delimiter. -/
theorem steinerOriginalPrefixGraphRaw_shape {n : ℕ} (graph : List (Fin n × Fin n)) (tape : List Bool) :
    ((encodeSteinerUnaryGraphSeedStart graph tape).map fun bit => (Sum.inr (Sum.inr bit) : GraphSelectionSymbol)) =
      steinerOriginalPrefixGraphOriginalWord graph ++ graphSelectionRawDivider ::
        tape.map (fun bit => Sum.inr (Sum.inr (steinerGraphSeedWordSymbol (some bit)))) := by
  simp only [encodeSteinerUnaryGraphSeedStart,encodeSteinerUnaryGraphSeedDecoder,List.map_append,List.map_cons,List.map_map,
    Function.comp_def,steinerOriginalPrefixGraphOriginalWord,graphSelectionRawDivider,steinerGraphSeedWordSymbol]
  rfl

theorem steinerOriginalPrefixGraphOriginalWord_safe {n : ℕ} (graph : List (Fin n × Fin n)) :
    graphSelectionRawDivider∉steinerOriginalPrefixGraphOriginalWord graph := by
  intro overlap
  obtain ⟨atom,_,equal⟩ := List.mem_map.mp overlap
  cases equal

private def graphSelectionNext (status marks : GraphSelectionWord) : GraphSelectionLabel :=
  if status.head?=some steinerOriginalPrefixGraphReadyMarker then
    if marks.isEmpty then graphSelectionCopyEntry .thin else .original
  else graphSelectionCopyEntry .early

private def graphSelectionGate (status marks raw early hub thin : GraphSelectionWord) :
    GraphSelectionRun (steinerUnaryOriginalPrefixGraphSelectionStart status marks raw early hub thin)
      (graphSelectionCfg (some (graphSelectionNext status marks)) (graphSelectionTable status marks raw early hub thin [] [] []))
      1 := by
  refine ⟨⟨1,?_⟩,le_rfl⟩
  let chart := graphSelectionTable status marks raw early hub thin [] [] []
  change (some (TM2.stepAux (graphSelectionProgram .select) none chart) : Option GraphSelectionHost.Cfg)=_
  have state : chart 0=status := rfl
  have events : chart 1=marks := rfl
  by_cases ready : status.head?=some steinerOriginalPrefixGraphReadyMarker
  · have bit : decide (status.head?=some steinerOriginalPrefixGraphReadyMarker)=true := decide_eq_true ready
    simp only [graphSelectionProgram,TM2.stepAux,state,events,bit,Bool.cond_true,graphSelectionNext,ite_eq_left ready]
    cases marks <;> rfl
  · have bit : decide (status.head?=some steinerOriginalPrefixGraphReadyMarker)=false := decide_eq_false_iff_not.mpr ready
    simp only [graphSelectionProgram,TM2.stepAux,state,bit,Bool.cond_false,graphSelectionGoto,graphSelectionNext,ite_eq_right ready]
    rfl

private theorem graphSelectionSetOut (status marks raw early hub thin reverse scratch out word : GraphSelectionWord) :
    Function.update (graphSelectionTable status marks raw early hub thin reverse scratch out) 8 word =
      graphSelectionTable status marks raw early hub thin reverse scratch word := by
  funext i
  fin_cases i <;> rfl

private noncomputable def graphSelectionCopy (part : GraphSelectionPart) (tapes : GraphSelectionTapes)
    (emptyReverse : tapes 6=[]) (emptyScratch : tapes 7=[]) :
    GraphSelectionRun (graphSelectionCfg (some (graphSelectionCopyEntry part)) tapes)
      (graphSelectionCfg (some (graphSelectionAfter part)) (Function.update tapes 8 (tapes (graphSelectionInput part)++tapes 8)))
      (3*(tapes (graphSelectionInput part)).length+3) := by
  let word := tapes (graphSelectionInput part)
  let prior := tapes 8
  let first := steinerStackWordCloneStart word prior
  let last := steinerStackWordCloneHalted word prior
  let slots := graphSelectionCloneSlots part
  let resume := graphSelectionAfter part
  let tag := graphSelectionCloneTag part
  let mount := StackIndexEmbedding.mountedReturn slots tag resume tapes
  have run := StackIndexEmbedding.mountedReturn_run slots tag resume tapes
    (base := GraphSelectionClone.m) (host := graphSelectionProgram) (fun _ => rfl)
    (steinerStackWordClone_run word prior)
  change GraphSelectionRun (mount first) (mount last) _ at run
  have firstCfg : mount first=graphSelectionCfg (some (graphSelectionCopyEntry part)) tapes := by
    apply congrArg (fun t : GraphSelectionTapes => (⟨some (graphSelectionCopyEntry part),none,t⟩ : GraphSelectionHost.Cfg))
    change StackIndexEmbedding.tapesAt slots (fun j => (first.stk j).map id) tapes=_
    simp only [List.map_id]
    funext p
    by_cases inBank : ∃ j,slots j=p
    · obtain ⟨j,rfl⟩ := inBank
      rw [StackIndexEmbedding.tapesAt_image]
      fin_cases j
      · rfl
      · exact emptyReverse.symm
      · exact emptyScratch.symm
      · rfl
    · exact StackIndexEmbedding.tapesAt_extra _ _ _ (fun j eq => inBank ⟨j,eq⟩)
  have lastCfg : mount last=graphSelectionCfg (some resume) (Function.update tapes 8 (word++prior)) := by
    apply congrArg (fun t : GraphSelectionTapes => (⟨some resume,none,t⟩ : GraphSelectionHost.Cfg))
    change StackIndexEmbedding.tapesAt slots (fun j => (last.stk j).map id) tapes=_
    simp only [List.map_id]
    funext p
    by_cases inBank : ∃ j,slots j=p
    · obtain ⟨j,rfl⟩ := inBank
      rw [StackIndexEmbedding.tapesAt_image]
      fin_cases j
      · have away : graphSelectionInput part≠(8 : GraphSelectionPorts) := by cases part <;> decide
        change word=Function.update tapes 8 (word++prior) (graphSelectionInput part)
        rw [Function.update_of_ne away]
      · change ([] : GraphSelectionWord)=Function.update tapes 8 (word++prior) 6
        rw [Function.update_of_ne (show (6 : GraphSelectionPorts)≠8 by decide),emptyReverse]
      · change ([] : GraphSelectionWord)=Function.update tapes 8 (word++prior) 7
        rw [Function.update_of_ne (show (7 : GraphSelectionPorts)≠8 by decide),emptyScratch]
      · change word++prior=Function.update tapes 8 (word++prior) 8
        rw [Function.update_self]
    · have apart (j : Fin 4) : slots j≠p := fun eq => inBank ⟨j,eq⟩
      have neq : p≠8 := fun eq => apart 3 eq.symm
      rw [StackIndexEmbedding.tapesAt_extra _ _ _ apart,Function.update_of_ne neq]
  rwa [firstCfg,lastCfg] at run

private theorem graphSelectionSetRaw (status marks raw early hub thin reverse scratch out word : GraphSelectionWord) :
    Function.update (graphSelectionTable status marks raw early hub thin reverse scratch out) 2 word =
      graphSelectionTable status marks word early hub thin reverse scratch out := by
  funext i
  fin_cases i <;> rfl

private theorem graphSelectionSetReverse (status marks raw early hub thin reverse scratch out word : GraphSelectionWord) :
    Function.update (graphSelectionTable status marks raw early hub thin reverse scratch out) 6 word =
      graphSelectionTable status marks raw early hub thin word scratch out := by
  funext i
  fin_cases i <;> rfl

private def graphSelectionFinish (status marks raw early hub thin out : GraphSelectionWord) :
    GraphSelectionRun (graphSelectionCfg (some .finish) (graphSelectionTable status marks raw early hub thin [] [] out))
      (steinerUnaryOriginalPrefixGraphSelectionHalted status marks raw early hub thin out) 1 :=
  ⟨⟨1,rfl⟩,le_rfl⟩

private noncomputable def graphSelectionRawBranch (status marks graphWord suffix early hub thin : GraphSelectionWord)
    (safe : graphSelectionRawDivider∉graphWord) :
    let raw := graphWord++graphSelectionRawDivider::suffix
    GraphSelectionRun (graphSelectionCfg (some .original) (graphSelectionTable status marks raw early hub thin [] [] []))
      (steinerUnaryOriginalPrefixGraphSelectionHalted status marks suffix early hub thin
        (steinerOriginalPrefixGraphFallbackMarker::graphWord)) (2*graphWord.length+2) := by
  intro raw
  let first := graphSelectionTable status marks raw early hub thin [] [] []
  let middle := graphSelectionTable status marks suffix early hub thin graphWord.reverse [] []
  have allowed (value : GraphSelectionSymbol) (present : value∈graphWord) :
      graphSelectionOriginal.accept (some value)=true := by
    simp only [StackPrefixMove.accept,graphSelectionOriginal]
    exact decide_eq_true (fun eq => safe (Option.some.inj eq ▸ present))
  have initial := graphSelectionOriginal.run (host := graphSelectionProgram) rfl graphWord
    (graphSelectionRawDivider::suffix) first rfl allowed rfl
  change GraphSelectionRun (graphSelectionCfg (some .original) first)
    (graphSelectionCfg (some .forwardOriginal) (Function.update (Function.update first 6 (graphWord.reverse++[])) 2 suffix)) _ at initial
  rw [List.append_nil,show first=graphSelectionTable status marks raw early hub thin [] [] [] from rfl,
    graphSelectionSetReverse,graphSelectionSetRaw] at initial
  have next := graphSelectionForward.runAll (host := graphSelectionProgram) rfl graphWord.reverse middle rfl rfl
  change GraphSelectionRun (graphSelectionCfg (some .forwardOriginal) middle)
    (graphSelectionCfg none (Function.update (Function.update middle 8
      ([steinerOriginalPrefixGraphFallbackMarker]++graphWord.reverse.reverse++[])) 6 [])) _ at next
  rw [List.reverse_reverse,List.append_nil,List.singleton_append,
    show middle=graphSelectionTable status marks suffix early hub thin graphWord.reverse [] [] from rfl,
    graphSelectionSetOut,graphSelectionSetReverse,List.length_reverse] at next
  have both := graphSelectionThen initial next
  exact ⟨both.toEvalsTo,both.steps_le_m.trans (by omega)⟩

private noncomputable def graphSelectionSeedBranch (status marks raw early hub thin : GraphSelectionWord) :
    GraphSelectionRun (graphSelectionCfg (some (graphSelectionCopyEntry .early)) (graphSelectionTable status marks raw early hub thin [] [] []))
      (steinerUnaryOriginalPrefixGraphSelectionHalted status marks raw early hub thin early) (3*early.length+4) := by
  let plan := graphSelectionTable status marks raw early hub thin [] [] []
  have copied := graphSelectionCopy .early plan rfl rfl
  change GraphSelectionRun (graphSelectionCfg (some (graphSelectionCopyEntry .early)) plan)
    (graphSelectionCfg (some .finish) (Function.update (graphSelectionTable status marks raw early hub thin [] [] []) 8 (early++[])))
    (3*early.length+3) at copied
  rw [List.append_nil,graphSelectionSetOut] at copied
  have completed := graphSelectionThen copied (graphSelectionFinish status marks raw early hub thin early)
  exact ⟨completed.toEvalsTo,completed.steps_le_m.trans (by omega)⟩

private noncomputable def graphSelectionCombinedBranch (status marks raw early hub thin : GraphSelectionWord) :
    GraphSelectionRun (graphSelectionCfg (some (graphSelectionCopyEntry .thin)) (graphSelectionTable status marks raw early hub thin [] [] []))
      (steinerUnaryOriginalPrefixGraphSelectionHalted status marks raw early hub thin (early++hub++thin))
      (3*(early.length+hub.length+thin.length)+10) := by
  let table := graphSelectionTable status marks raw early hub thin [] []
  have stepThin := graphSelectionCopy .thin (table []) rfl rfl
  have stepHub := graphSelectionCopy .hub (table thin) rfl rfl
  have stepEarly := graphSelectionCopy .early (table (hub++thin)) rfl rfl
  change GraphSelectionRun (graphSelectionCfg (some (graphSelectionCopyEntry .thin)) (table []))
    (graphSelectionCfg (some (graphSelectionCopyEntry .hub)) (Function.update (table []) 8 (thin++[])))
    (3*thin.length+3) at stepThin
  change GraphSelectionRun (graphSelectionCfg (some (graphSelectionCopyEntry .hub)) (table thin))
    (graphSelectionCfg (some (graphSelectionCopyEntry .early)) (Function.update (table thin) 8 (hub++thin)))
    (3*hub.length+3) at stepHub
  change GraphSelectionRun (graphSelectionCfg (some (graphSelectionCopyEntry .early)) (table (hub++thin)))
    (graphSelectionCfg (some .finish) (Function.update (table (hub++thin)) 8 (early++(hub++thin))))
    (3*early.length+3) at stepEarly
  simp only [table,List.append_nil,graphSelectionSetOut] at stepThin stepHub stepEarly
  let out := early++(hub++thin)
  have all := graphSelectionThen (graphSelectionThen (graphSelectionThen stepThin stepHub) stepEarly)
    (graphSelectionFinish status marks raw early hub thin out)
  have within : ((3*thin.length+3)+(3*hub.length+3)+(3*early.length+3))+1 ≤
      3*(early.length+hub.length+thin.length)+10 := by omega
  have ret : GraphSelectionRun
      (graphSelectionCfg (some (graphSelectionCopyEntry .thin)) (table []))
      (steinerUnaryOriginalPrefixGraphSelectionHalted status marks raw early hub thin out)
      (3*(early.length+hub.length+thin.length)+10) :=
    ⟨all.toEvalsTo,all.steps_le_m.trans within⟩
  simpa only [table,out,List.append_assoc] using ret

/-- Select the exact graph word and charge only affine work in the live input lengths. -/
noncomputable def steinerUnaryOriginalPrefixGraphSelectionMachine_run (status marks original suffix early hub thin : GraphSelectionWord)
    (safe : graphSelectionRawDivider∉original) :
    let raw := original++graphSelectionRawDivider::suffix
    let accepted := decide (status.head?=some steinerOriginalPrefixGraphReadyMarker)
    let fallback := accepted && !marks.isEmpty
    let out := if fallback then steinerOriginalPrefixGraphFallbackMarker::original
      else if accepted then early++hub++thin else early
    GraphSelectionRun (steinerUnaryOriginalPrefixGraphSelectionStart status marks raw early hub thin)
      (steinerUnaryOriginalPrefixGraphSelectionHalted status marks (if fallback then suffix else raw) early hub thin out)
      (3*(raw.length+early.length+hub.length+thin.length)+11) := by
  intro raw accepted fallback out
  let chart := graphSelectionTable status marks raw early hub thin [] [] []
  have start := graphSelectionGate status marks raw early hub thin
  by_cases hasSeed : status.head?=some steinerOriginalPrefixGraphReadyMarker
  · have bit : accepted=true := decide_eq_true hasSeed
    simp only [graphSelectionNext,ite_eq_left hasSeed] at start
    by_cases noMiss : marks.isEmpty
    · rw [ite_eq_left noMiss] at start
      have post := graphSelectionCombinedBranch status marks raw early hub thin
      have run := graphSelectionThen start post
      have clean : fallback=false := by simp only [fallback,bit,Bool.true_and,noMiss,Bool.not_true]
      simp only [out,clean,bit,Bool.false_eq_true,ite_false,ite_true]
      exact ⟨run.toEvalsTo,run.steps_le_m.trans (by omega)⟩
    · rw [ite_eq_right noMiss] at start
      have post := graphSelectionRawBranch status marks original suffix early hub thin safe
      have run := graphSelectionThen start post
      have found : fallback=true := by simp [fallback,bit,noMiss]
      simp only [out,found,ite_true]
      have length : original.length≤raw.length := by
        simp only [raw,List.length_append]
        exact Nat.le_add_right _ _
      exact ⟨run.toEvalsTo,run.steps_le_m.trans (by omega)⟩
  · have bit : accepted=false := decide_eq_false_iff_not.mpr hasSeed
    simp only [graphSelectionNext,ite_eq_right hasSeed] at start
    have post := graphSelectionSeedBranch status marks raw early hub thin
    have run := graphSelectionThen start post
    have clean : fallback=false := by simp only [fallback,bit,Bool.false_and]
    simp only [out,clean,bit,Bool.false_eq_true,ite_false]
    exact ⟨run.toEvalsTo,run.steps_le_m.trans (by omega)⟩

/-- The final word encodes the original graph or the chronological phase purchases, according to the live status. -/
def steinerOriginalPrefixGraphSelectedWord (status marks original early hub thin : GraphSelectionWord) : GraphSelectionWord :=
  if status.head?=some steinerOriginalPrefixGraphReadyMarker then
    if marks.isEmpty then early++hub++thin else steinerOriginalPrefixGraphFallbackMarker::original
  else early

/-- The raw graph-and-seed tape loses its graph prefix only in the original-graph fallback. -/
def steinerOriginalPrefixGraphSelectedRaw (status marks raw suffix : GraphSelectionWord) : GraphSelectionWord :=
  if status.head?=some steinerOriginalPrefixGraphReadyMarker ∧ !marks.isEmpty then suffix else raw

/-- A selector entered on the actual original graph serialization returns the exact live graph word. -/
noncomputable def steinerUnaryOriginalPrefixGraphSelectionRun_original {n : ℕ}
    (graph : List (Fin n × Fin n)) (tape : List Bool) (status marks early hub thin : GraphSelectionWord) :
    let raw := (encodeSteinerUnaryGraphSeedStart graph tape).map fun bit => (Sum.inr (Sum.inr bit) : GraphSelectionSymbol)
    let suffix := tape.map (fun bit => (Sum.inr (Sum.inr (steinerGraphSeedWordSymbol (some bit))) : GraphSelectionSymbol))
    let original := steinerOriginalPrefixGraphOriginalWord graph
    let out := steinerOriginalPrefixGraphSelectedWord status marks original early hub thin
    GraphSelectionRun (steinerUnaryOriginalPrefixGraphSelectionStart status marks raw early hub thin)
      (steinerUnaryOriginalPrefixGraphSelectionHalted status marks
        (steinerOriginalPrefixGraphSelectedRaw status marks raw suffix) early hub thin out)
      (3*(raw.length+early.length+hub.length+thin.length)+11) := by
  intro raw suffix original out
  have shape : raw=original++graphSelectionRawDivider::suffix := steinerOriginalPrefixGraphRaw_shape graph tape
  have run := steinerUnaryOriginalPrefixGraphSelectionMachine_run status marks original suffix early hub thin
    (steinerOriginalPrefixGraphOriginalWord_safe graph)
  rw [shape]
  by_cases ready : status.head?=some steinerOriginalPrefixGraphReadyMarker <;>
    cases miss : marks.isEmpty <;> simpa [out,steinerOriginalPrefixGraphSelectedWord,
      steinerOriginalPrefixGraphSelectedRaw,ready,miss] using run

/-- The nine live ports at entry are the status, markers, raw graph, three phases, and three empty tapes. -/
theorem steinerUnaryOriginalPrefixGraphSelectionStart_tapes (status marks raw early hub thin : GraphSelectionWord) :
    (steinerUnaryOriginalPrefixGraphSelectionStart status marks raw early hub thin).stk=
      ![status,marks,raw,early,hub,thin,[],[],[]] := rfl

/-- The selected graph is at port eight in the final configuration. -/
theorem steinerUnaryOriginalPrefixGraphSelectionHalted_output (status marks raw early hub thin out : GraphSelectionWord) :
    (steinerUnaryOriginalPrefixGraphSelectionHalted status marks raw early hub thin out).stk 8=out := rfl

end OnlineReachabilityPreservers
