import OnlineReachabilityPreservers.SteinerUnaryLateHubReplayPurchaseMachine
import OnlineReachabilityPreservers.SteinerStackWordCopy

/-! Feed the actual original graph and finite seed into the late hub purchase program. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev OriginalHubSymbol := SteinerGraphSeedStartSymbol
private abbrev OriginalHubWord := List OriginalHubSymbol
private abbrev OriginalHubPorts := Fin (823+2)
private abbrev OriginalHubWork (height : ℕ) := steinerUnaryLateHubReplayPurchaseMachine height
private instance : Fintype OriginalHubSymbol := (OriginalHubWork 0).Γk₀Fin
private instance : Fintype (OriginalHubWork 0).Λ := (OriginalHubWork 0).ΛFin
private instance : Fintype (OriginalHubWork 0).σ := (OriginalHubWork 0).σFin

private inductive OriginalHubLabel where
  | copySeed | restoreSeed | markSeed | run (stage : (OriginalHubWork 0).Λ) | finish
  deriving Fintype

private abbrev OriginalHubRegister := Option OriginalHubSymbol × (OriginalHubWork 0).σ
private abbrev OriginalHubCode := StackMachineTag.Program OriginalHubPorts OriginalHubSymbol OriginalHubLabel OriginalHubRegister
private def originalHubRegister (seen : Option OriginalHubSymbol) : OriginalHubRegister := (seen,(OriginalHubWork 0).initialState)
private def originalHubInitial : OriginalHubRegister := originalHubRegister none
private def originalHubSlots : Fin 823 ↪ OriginalHubPorts := Fin.castAddEmb 2
private def originalHubEntry (height : ℕ) : OriginalHubLabel := .run (OriginalHubWork height).main

private def originalHubCopy : StackWordCopy OriginalHubPorts OriginalHubSymbol OriginalHubLabel OriginalHubRegister where
  source := 823
  scratch := 824
  destination := 464
  source_scratch := by decide
  source_destination := by decide
  scratch_destination := by decide
  scan := .copySeed
  restore := .restoreSeed
  after := some .markSeed
  initial := originalHubInitial
  record := originalHubRegister
  read := Prod.fst
  read_record _ := rfl

private def originalHubTag : StackMachineTag OriginalHubSymbol OriginalHubSymbol (OriginalHubWork 0).Λ
    OriginalHubLabel (OriginalHubWork 0).σ OriginalHubRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister := fun r => (none,r)
  readRegister := Prod.snd
  writeLabel := .run
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def originalHubProgram (height : ℕ) : OriginalHubLabel → OriginalHubCode
  | .copySeed => originalHubCopy.scanCode
  | .restoreSeed => originalHubCopy.restorePart.code
  | .markSeed => push 464 (fun _ => steinerGraphSeedEarlyDivider)
      (load (fun _ => originalHubInitial) (goto fun _ => originalHubEntry height))
  | .run stage => StackIndexEmbedding.statement originalHubSlots
      (originalHubTag.returningStatement .finish ((OriginalHubWork height).m stage))
  | .finish => load (fun _ => originalHubInitial) halt

/-- Retain the original input and hand its exact byte-reversed seed word to the hub worker. -/
abbrev steinerUnaryOriginalLateHubPurchasesMachine (height : ℕ) : FinTM2 where
  K := OriginalHubPorts
  k₀ := 823
  k₁ := 711
  Γ _ := OriginalHubSymbol
  Λ := OriginalHubLabel
  σ := OriginalHubRegister
  main := .copySeed
  initialState := originalHubInitial
  m := originalHubProgram height

private abbrev OriginalHubHost := steinerUnaryOriginalLateHubPurchasesMachine
private abbrev OriginalHubTapes := OriginalHubPorts → OriginalHubWord
private abbrev OriginalHubRun {height : ℕ} (first last : (OriginalHubHost height).Cfg) (ticks : ℕ) :=
  EvalsToInTime (OriginalHubHost height).step first (some last) ticks

private def originalHubTape (low : Fin 823 → OriginalHubWord) (raw : OriginalHubWord) : OriginalHubTapes :=
  Fin.addCases low (![raw,[]] : Fin 2 → OriginalHubWord)

private def originalHubCfg (height : ℕ) (stage : Option OriginalHubLabel) (tapes : OriginalHubTapes) :
    (OriginalHubHost height).Cfg := ⟨stage,originalHubInitial,tapes⟩

/-- Start with the original input on its own tape and the already revealed late portion. -/
def steinerUnaryOriginalLateHubPurchasesStart (height : ℕ) (raw queued : OriginalHubWord) :
    (OriginalHubHost height).Cfg :=
  originalHubCfg height (some .copySeed)
    (originalHubTape (steinerUnaryLateHubReplayPurchaseStart height queued [] [] []).stk raw)

/-- Preserve the original input alongside the exact native purchase response. -/
def steinerUnaryOriginalLateHubPurchasesHalted (height : ℕ) (raw : OriginalHubWord) (low : (OriginalHubWork height).Cfg) :
    (OriginalHubHost height).Cfg :=
  originalHubCfg height none (originalHubTape low.stk raw)

private def originalHubThen {height : ℕ} {first middle last : (OriginalHubHost height).Cfg} {x y : ℕ}
    (before : OriginalHubRun first middle x) (after : OriginalHubRun middle last y) :
    OriginalHubRun first last (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ before after

private noncomputable def originalHubMounted (height : ℕ) (raw : OriginalHubWord) (state : (OriginalHubWork height).Cfg) :
    (OriginalHubHost height).Cfg :=
  StackIndexEmbedding.mountedReturn originalHubSlots originalHubTag .finish (originalHubTape (fun _ => []) raw) state

private theorem originalHubMounted_tapes (height : ℕ) (raw : OriginalHubWord) (state : (OriginalHubWork height).Cfg) :
    (originalHubMounted height raw state).stk=originalHubTape state.stk raw := by
  change StackIndexEmbedding.tapesAt originalHubSlots (fun i => (state.stk i).map id) (originalHubTape (fun _ => []) raw)=_
  simp only [List.map_id]
  funext port
  refine Fin.addCases (m := 823) (n := 2) ?_ ?_ port
  · intro i
    change StackIndexEmbedding.tapesAt originalHubSlots state.stk (originalHubTape (fun _ => []) raw)
      (originalHubSlots i)=_
    rw [StackIndexEmbedding.tapesAt_image]
    simp only [originalHubTape,Fin.addCases_left]
  · intro i
    rw [StackIndexEmbedding.tapesAt_extra]
    · simp only [originalHubTape,Fin.addCases_right]
    · intro j equal
      have val := congrArg Fin.val equal
      change j.val=823+i.val at val
      omega


set_option maxRecDepth 4096 in
private theorem originalHubWorkerSetSeed (height : ℕ) (queue seed : OriginalHubWord) :
    Function.update (steinerUnaryLateHubReplayPurchaseStart height queue [] [] []).stk 464 seed=
      (steinerUnaryLateHubReplayPurchaseStart height queue seed [] []).stk := by
  let slotWords (word : OriginalHubWord) : Fin 6 → OriginalHubWord := ![queue,[],word,[],[],[]]
  let middle : Fin 355 → OriginalHubWord := Fin.addCases (m := 353) (n := 2)
    (motive := fun _ => OriginalHubWord) (fun _ => []) (![[],[]] : Fin 2 → OriginalHubWord)
  let bank (word : OriginalHubWord) : Fin 823 → OriginalHubWord :=
    Fin.addCases (m := 468) (n := 355) (motive := fun _ => OriginalHubWord)
      (Fin.addCases (m := 462) (n := 6) (motive := fun _ => OriginalHubWord) (fun _ => []) (slotWords word)) middle
  change Function.update (bank []) 464 seed=bank seed
  funext p
  refine Fin.addCases (m := 468) (n := 355) ?_ ?_ p
  · intro lower
    refine Fin.addCases (m := 462) (n := 6) ?_ ?_ lower
    · intro i
      have away : Fin.castAdd 355 (Fin.castAdd 6 i)≠(464 : Fin 823) := by
        intro same
        have val := congrArg Fin.val same
        change i.val=464 at val
        omega
      rw [Function.update_of_ne away]
      simp only [bank,Fin.addCases_left]
    · intro i
      fin_cases i <;> rfl
  · intro i
    have away : Fin.natAdd 468 i≠(464 : Fin 823) := by
      intro same
      have val := congrArg Fin.val same
      change 468+i.val=464 at val
      omega
    rw [Function.update_of_ne away]
    simp only [bank,Fin.addCases_right]

private theorem originalHubSetSeed (low : Fin 823 → OriginalHubWord) (raw seed : OriginalHubWord) :
    Function.update (originalHubTape low raw) 464 seed=originalHubTape (Function.update low 464 seed) raw := by
  funext port
  refine Fin.addCases (m := 823) (n := 2) ?_ ?_ port
  · intro p
    by_cases slot : p=464
    · subst p
      change Function.update (originalHubTape low raw) 464 seed 464=_
      rw [Function.update_self]
      simp only [originalHubTape,Fin.addCases_left,Function.update_self]
    · have away : Fin.castAdd 2 p≠(464 : OriginalHubPorts) :=
        fun same => slot (Fin.ext (congrArg (Fin.val : OriginalHubPorts → ℕ) same))
      simp only [Function.update_of_ne away,originalHubTape,Fin.addCases_left,Function.update_of_ne slot]
  · intro p
    have away : Fin.natAdd 823 p≠(464 : OriginalHubPorts) := by
      intro same
      have val := congrArg Fin.val same
      change 823+p.val=464 at val
      omega
    simp only [Function.update_of_ne away,originalHubTape,Fin.addCases_right]

set_option maxRecDepth 4096 in
private noncomputable def originalHubInitialize (height : ℕ) (raw queue : OriginalHubWord) :
    let seed := steinerGraphSeedEarlyDivider::raw.reverse
    OriginalHubRun (steinerUnaryOriginalLateHubPurchasesStart height raw queue)
      (originalHubMounted height raw (steinerUnaryLateHubReplayPurchaseStart height queue seed [] []))
      (2*raw.length+3) := by
  intro seed
  let first := steinerUnaryOriginalLateHubPurchasesStart height raw queue
  let copied := Function.update first.stk 464 raw.reverse
  let worker := steinerUnaryLateHubReplayPurchaseStart height queue seed [] []
  have empty : first.stk 464=[] := rfl
  have read := originalHubCopy.run (host := originalHubProgram height) rfl rfl raw first.stk rfl rfl
  change OriginalHubRun first (originalHubCfg height (some .markSeed)
    (Function.update first.stk 464 (raw.reverse++first.stk 464))) _ at read
  rw [empty,List.append_nil] at read
  have chart : Function.update copied 464 seed=originalHubTape worker.stk raw := by
    rw [show copied=Function.update first.stk 464 raw.reverse from rfl,Function.update_idem]
    change Function.update (originalHubTape (steinerUnaryLateHubReplayPurchaseStart height queue [] [] []).stk raw) 464 seed=_
    rw [originalHubSetSeed,originalHubWorkerSetSeed]
  have mark : OriginalHubRun (originalHubCfg height (some .markSeed) copied) (originalHubMounted height raw worker) 1 := by
    refine ⟨⟨1,?_⟩,le_rfl⟩
    have top : copied 464=raw.reverse := Function.update_self (464 : OriginalHubPorts) raw.reverse first.stk
    change (some (TM2.stepAux (originalHubProgram height .markSeed) originalHubInitial copied) :
      Option (OriginalHubHost height).Cfg)=_
    simp only [originalHubProgram,TM2.stepAux,top]
    change (some (originalHubCfg height (some (originalHubEntry height)) (Function.update copied 464 seed)))=_
    rw [chart]
    exact congrArg some ((congrArg (originalHubCfg height (some (originalHubEntry height)))
      (originalHubMounted_tapes height raw worker)).symm)
  have done := originalHubThen read mark
  exact done

/-- Account for the linear original-input copy and the existing late purchase clock. -/
noncomputable def steinerUnaryOriginalLateHubPurchasesClock (height : ℕ) : Polynomial ℕ :=
  (steinerUnaryLateHubReplayPurchaseClock height).comp (Polynomial.X+Polynomial.C 1)+
    Polynomial.C 2*Polynomial.X+Polynomial.C 4

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
/-- From the original input and revealed late requests, return the actual two-orientation hub purchases. -/
noncomputable def steinerUnaryOriginalLateHubPurchasesMachine_run {n : ℕ} (height : ℕ)
    (graph : List (Fin n × Fin n)) (tape : List Bool) (revealed : List (Fin n × Fin n)) :
    let raw := encodeSteinerUnaryGraphSeedStart graph tape
    let queue := encodeSteinerUnaryCutRowStream revealed
    let final := steinerUnaryLateHubReplayPurchaseFinal height graph tape ([],[]) revealed
    OriginalHubRun (steinerUnaryOriginalLateHubPurchasesStart height raw queue)
      (steinerUnaryOriginalLateHubPurchasesHalted height raw final)
      ((steinerUnaryOriginalLateHubPurchasesClock height).eval (raw.length+queue.length)) := by
  intro raw queue final
  let seed := steinerUnaryLateHubSeedPrefix graph tape
  let first := steinerUnaryLateHubReplayPurchaseStart height queue seed [] []
  let time := (steinerUnaryLateHubReplayPurchaseClock height).eval (seed.length+queue.length)
  have certified := steinerUnaryLateHubReplayPurchaseMachine_run height graph tape ([],[]) revealed
  change EvalsToInTime (OriginalHubWork height).step first (some final) _ at certified
  simp only [encodeSteinerUnaryCutRowStream, List.map_nil, encodeSteinerUnaryArcRows] at certified
  have runtime : EvalsToInTime (OriginalHubWork height).step first (some final) time := certified
  have mounted := StackIndexEmbedding.mountedReturn_run originalHubSlots originalHubTag .finish
    (originalHubTape (fun _ => []) raw) (base := (OriginalHubWork height).m)
    (host := originalHubProgram height) (fun _ => rfl) runtime
  change OriginalHubRun (originalHubMounted height raw first) (originalHubMounted height raw final) time at mounted
  have seedShape : seed=steinerGraphSeedEarlyDivider::raw.reverse := by
    simp only [seed,steinerUnaryLateHubSeedPrefix,List.reverse_append,List.reverse_singleton,List.singleton_append]
    rfl
  have setup := originalHubInitialize height raw queue
  rw [← seedShape] at setup
  change OriginalHubRun (steinerUnaryOriginalLateHubPurchasesStart height raw queue) (originalHubMounted height raw first) _ at setup
  have halt : OriginalHubRun (originalHubMounted height raw final) (steinerUnaryOriginalLateHubPurchasesHalted height raw final) 1 := by
    refine ⟨⟨1,?_⟩,le_rfl⟩
    let done := originalHubMounted height raw final
    have returned : done.l=some OriginalHubLabel.finish :=
      originalHubTag.returningConfiguration_label_of_halt .finish final rfl
    change (done.l.map fun l => TM2.stepAux (originalHubProgram height l) done.var done.stk)=_
    rw [returned,originalHubMounted_tapes]
    rfl
  have length : seed.length+queue.length=raw.length+queue.length+1 := by
    simp only [seed,steinerUnaryLateHubSeedPrefix,List.reverse_append,List.reverse_singleton,List.singleton_append,List.length_cons,List.length_reverse,raw]
    omega
  have total := originalHubThen (originalHubThen setup mounted) halt
  refine ⟨total.toEvalsTo,total.steps_le_m.trans ?_⟩
  simp only [steinerUnaryOriginalLateHubPurchasesClock,Polynomial.eval_add,Polynomial.eval_comp,Polynomial.eval_C,
    Polynomial.eval_X,Polynomial.eval_mul]
  change 2*raw.length+3+time+1≤(steinerUnaryLateHubReplayPurchaseClock height).eval
    (raw.length+queue.length+1)+2*(raw.length+queue.length)+4
  have charged : time=(steinerUnaryLateHubReplayPurchaseClock height).eval (raw.length+queue.length+1) := by
    change (steinerUnaryLateHubReplayPurchaseClock height).eval (seed.length+queue.length)=_
    rw [length]
  rw [charged]
  omega

set_option maxRecDepth 4096 in
/-- The joined hub arcs are read in their original directions, and the raw input is restored. -/
theorem steinerUnaryOriginalLateHubPurchases_tapes {n : ℕ} (height : ℕ) (graph : List (Fin n × Fin n))
    (tape : List Bool) (revealed : List (Fin n × Fin n)) :
    let raw := encodeSteinerUnaryGraphSeedStart graph tape
    let out := steinerUnaryOriginalLateHubPurchasesHalted height raw
      (steinerUnaryLateHubReplayPurchaseFinal height graph tape ([],[]) revealed)
    out.stk 711=encodeSteinerUnaryCutRowStream (steinerUnaryLateHubReplayPurchaseRows height graph tape ([],[]) revealed) ∧
      out.stk 823=raw ∧ out.stk 824=[] := by
  intro raw out
  have joined := steinerUnaryLateHubReplayPurchaseFinal_rows height graph tape ([],[]) revealed
  let low := steinerUnaryLateHubReplayPurchaseFinal height graph tape ([],[]) revealed
  change originalHubTape low.stk raw (Fin.castAdd 2 (711 : Fin 823))=_ ∧ _ ∧ _
  rw [originalHubTape,Fin.addCases_left]
  exact ⟨joined,rfl,rfl⟩

/-- At the start of the late stage, the two native hub histories are both empty. -/
theorem steinerUnaryOriginalLateHubPurchases_graph {n : ℕ} (height : ℕ) (graph : List (Fin n × Fin n))
    (tape : List Bool) (early : EarlySteinerRule graph.toFinset) (limit : ℕ) (history : SteinerPhaseTraces (Fin n))
    (requests : List (Fin n × Fin n)) (hitsEmpty : history.hits=[])
    {fields : SteinerSeedFieldLists ((forestScale graph.toFinset height).log2+1) (Fintype.card (Fin n)) graph.toFinset.card}
    (adequate : steinerBitBudget graph.toFinset height≤tape.length)
    (decoded : steinerGraphSeedFieldsOfTape height graph (tape.take (steinerBitBudget graph.toFinset height))=some fields)
    (afterEarly : limit≤history.early.length) :
    let draws := fields.2.1.map (fun row => ((steinerVertexIndex (Fin n)).symm row.1,row.2))
    let hubs := (draws.map Prod.fst).toFinset
    (steinerUnaryLateHubReplayPurchaseRows height graph tape ([],[]) requests).toFinset =
      hubPreserver graph.toFinset hubs (requests.foldl (steinerPhaseStep early limit hubs) history).hits := by
  simpa only [hitsEmpty,steinerLateHubLegHistory,hitRequests,List.filterMap_nil,List.map_nil] using
    steinerUnaryLateHubReplayPurchaseRows_phase height graph tape early limit history requests adequate decoded afterEarly

end OnlineReachabilityPreservers
