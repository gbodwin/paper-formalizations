import OnlineReachabilityPreservers.SteinerUnaryLateHubReplayMachine

/-! Turn the completed chronological hub histories into the exact joined purchases. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev HubBatchArc (n : ℕ) := Fin n × Fin n
private abbrev HubBatchHistory (n : ℕ) := List (HubBatchArc n) × List (HubBatchArc n)
private abbrev HubBatchSymbol := SteinerGraphSeedStartSymbol
private abbrev HubBatchWord := List HubBatchSymbol
private abbrev HubBatchReplay (height : ℕ) := steinerUnaryLateHubReplayMachine height
private abbrev HubBatchBuy := steinerUnaryLateHubPurchaseMachine
private abbrev HubBatchPorts := Fin (468+(353+2))
private abbrev HubBatchTapes := HubBatchPorts → HubBatchWord
private abbrev HubBatchReplayTapes := Fin 468 → HubBatchWord
private abbrev HubBatchBuyTapes := Fin 353 → HubBatchWord

private instance : Fintype HubBatchSymbol := HubBatchBuy.Γk₀Fin
private instance : DecidableEq HubBatchSymbol :=
  inferInstanceAs (DecidableEq (Unit ⊕ (Bool ⊕ (Bool ⊕ Option Bool))))
private instance : Fintype (HubBatchReplay 0).Λ := (HubBatchReplay 0).ΛFin
private instance : Fintype (HubBatchReplay 0).σ := (HubBatchReplay 0).σFin
private instance : Fintype HubBatchBuy.Λ := HubBatchBuy.ΛFin
private instance : Fintype HubBatchBuy.σ := HubBatchBuy.σFin

private inductive HubBatchCopySource where
  | incoming | outgoing | seed
  deriving DecidableEq

private instance : Fintype HubBatchCopySource where
  elems := {.incoming,.outgoing,.seed}
  complete kind := by cases kind <;> decide

private inductive HubBatchLabel where
  | replay (state : (HubBatchReplay 0).Λ)
  | copy (kind : HubBatchCopySource) | restore (kind : HubBatchCopySource)
  | graph | turn
  | buy (state : HubBatchBuy.Λ)
  | finish
  deriving Fintype

private abbrev HubBatchRegister := Option HubBatchSymbol × (HubBatchReplay 0).σ × HubBatchBuy.σ
private abbrev HubBatchCode := StackMachineTag.Program HubBatchPorts HubBatchSymbol HubBatchLabel HubBatchRegister
private def hubBatchInitial : HubBatchRegister := (none,(HubBatchReplay 0).initialState,HubBatchBuy.initialState)
private def hubBatchRecord (seen : Option HubBatchSymbol) : HubBatchRegister := (seen,hubBatchInitial.2)
private def hubBatchDivider : HubBatchSymbol := steinerGraphSeedEarlyDivider

private def hubBatchLow : Fin 468 ↪ HubBatchPorts := Fin.castAddEmb (353+2)
private def hubBatchMiddle : Fin 353 ↪ HubBatchPorts := (Fin.castAddEmb 2).trans (Fin.natAddEmb 468)
private def hubBatchScratch : Fin 2 ↪ HubBatchPorts := (Fin.natAddEmb 353).trans (Fin.natAddEmb 468)

private def hubBatchReplayTag : StackMachineTag HubBatchSymbol HubBatchSymbol
    (HubBatchReplay 0).Λ HubBatchLabel (HubBatchReplay 0).σ HubBatchRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister r := (none,r,HubBatchBuy.initialState)
  readRegister := fun r => r.2.1
  writeLabel := .replay
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def hubBatchBuyTag : StackMachineTag HubBatchSymbol HubBatchSymbol
    HubBatchBuy.Λ HubBatchLabel HubBatchBuy.σ HubBatchRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister r := (none,(HubBatchReplay 0).initialState,r)
  readRegister := fun r => r.2.2
  writeLabel := .buy
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def hubBatchSourcePort : HubBatchCopySource → HubBatchPorts
  | .incoming => hubBatchLow 466
  | .outgoing => hubBatchLow 467
  | .seed => hubBatchLow 464
private def hubBatchDestinationPort : HubBatchCopySource → HubBatchPorts
  | .incoming => hubBatchMiddle 63
  | .outgoing => hubBatchMiddle 236
  | .seed => hubBatchScratch 0
private def hubBatchAfterCopy : HubBatchCopySource → HubBatchLabel
  | .incoming => .copy .outgoing
  | .outgoing => .copy .seed
  | .seed => .graph

private def hubBatchCopy (kind : HubBatchCopySource) : StackWordCopy HubBatchPorts HubBatchSymbol HubBatchLabel HubBatchRegister where
  source := hubBatchSourcePort kind
  scratch := hubBatchScratch 1
  destination := hubBatchDestinationPort kind
  source_scratch := by cases kind <;> decide
  source_destination := by cases kind <;> decide
  scratch_destination := by cases kind <;> decide
  scan := .copy kind
  restore := .restore kind
  after := some (hubBatchAfterCopy kind)
  initial := hubBatchInitial
  record := hubBatchRecord
  read := Prod.fst
  read_record _ := rfl

private def hubBatchTakeGraph : StackPrefixMove HubBatchPorts HubBatchSymbol HubBatchLabel HubBatchRegister where
  source := hubBatchScratch 0
  destination := hubBatchScratch 1
  apart := by decide
  delimiter := some hubBatchDivider
  insert := []
  again := .graph
  after := some .turn
  initial := hubBatchInitial
  record := hubBatchRecord
  read := Prod.fst
  read_record _ := rfl

private def hubBatchTurnGraph : StackPrefixMove HubBatchPorts HubBatchSymbol HubBatchLabel HubBatchRegister where
  source := hubBatchScratch 1
  destination := hubBatchMiddle 346
  apart := by decide
  delimiter := none
  insert := []
  again := .turn
  after := some (.buy HubBatchBuy.main)
  initial := hubBatchInitial
  record := hubBatchRecord
  read := Prod.fst
  read_record _ := rfl

private def hubBatchProgram (height : ℕ) : HubBatchLabel → HubBatchCode
  | .replay state => StackIndexEmbedding.statement hubBatchLow <|
      hubBatchReplayTag.returningStatement (.copy .incoming) ((HubBatchReplay height).m state)
  | .copy kind => (hubBatchCopy kind).scanCode
  | .restore kind => (hubBatchCopy kind).restorePart.code
  | .graph => hubBatchTakeGraph.code
  | .turn => hubBatchTurnGraph.code
  | .buy state => StackIndexEmbedding.statement hubBatchMiddle <|
      hubBatchBuyTag.returningStatement .finish (HubBatchBuy.m state)
  | .finish => halt

/-- Replay the given late arrivals, then compute the final hub edges in both orientations. -/
abbrev steinerUnaryLateHubReplayPurchaseMachine (height : ℕ) : FinTM2 where
  K := HubBatchPorts
  k₀ := hubBatchLow (HubBatchReplay height).k₀
  k₁ := hubBatchMiddle HubBatchBuy.k₁
  Γ _ := HubBatchSymbol
  Λ := HubBatchLabel
  σ := HubBatchRegister
  main := .replay (HubBatchReplay height).main
  initialState := hubBatchInitial
  m := hubBatchProgram height

private abbrev HubBatchHost := steinerUnaryLateHubReplayPurchaseMachine
private structure HubBatchScratch where
  frame : HubBatchWord := []
  flipped : HubBatchWord := []
private def hubBatchScratchFields (s : HubBatchScratch) : Fin 2 → HubBatchWord := ![s.frame,s.flipped]
private def hubBatchTapes (replay : HubBatchReplayTapes) (buy : HubBatchBuyTapes) (scratch : HubBatchScratch) : HubBatchTapes :=
  Fin.addCases replay (Fin.addCases buy (hubBatchScratchFields scratch))
private def hubBatchCfg (height : ℕ) (label : Option HubBatchLabel) (replay : HubBatchReplayTapes) (buy : HubBatchBuyTapes)
    (scratch : HubBatchScratch := {}) : (HubBatchHost height).Cfg := ⟨label,hubBatchInitial,hubBatchTapes replay buy scratch⟩
private abbrev HubBatchRun {height : ℕ} (first last : (HubBatchHost height).Cfg) (ticks : ℕ) :=
  EvalsToInTime (HubBatchHost height).step first (some last) ticks

/-- Supply the saved seed word, original late requests, and any earlier chronological hub histories. -/
def steinerUnaryLateHubReplayPurchaseStart (height : ℕ) (queue seed left right : HubBatchWord) : (HubBatchHost height).Cfg :=
  hubBatchCfg height (some (HubBatchHost height).main) (steinerUnaryLateHubReplayStart height queue seed left right).stk (fun _ => [])

/-- Retain both child archives, including the purchased edges on the purchase worker's output tape. -/
def steinerUnaryLateHubReplayPurchaseHalted (height : ℕ) (history : HubBatchReplayTapes) (purchased : HubBatchBuyTapes)
    (finiteTape : HubBatchWord) : (HubBatchHost height).Cfg := hubBatchCfg height none history purchased {frame := finiteTape}

/-- The final purchased rows of the exact finite-tape replay. -/
noncomputable def steinerUnaryLateHubReplayPurchaseRows {n : ℕ} (height : ℕ) (graph : List (HubBatchArc n)) (tape : List Bool)
    (history : HubBatchHistory n) (requests : List (HubBatchArc n)) : List (HubBatchArc n) :=
  let rows := steinerUnaryLateHubReplayRows height graph tape history requests
  steinerUnaryLateHubPurchaseRows graph rows.1 rows.2

/-- With an accepted seed, the original late prefix purchases exactly the `hubPreserver` of Section 5. -/
theorem steinerUnaryLateHubReplayPurchaseRows_phase {n : ℕ} (height : ℕ) (graph : List (HubBatchArc n)) (tape : List Bool)
    (early : EarlySteinerRule graph.toFinset) (limit : ℕ) (history : SteinerPhaseTraces (Fin n))
    (requests : List (HubBatchArc n))
    {fields : SteinerSeedFieldLists ((forestScale graph.toFinset height).log2+1) (Fintype.card (Fin n)) graph.toFinset.card}
    (adequate : steinerBitBudget graph.toFinset height≤tape.length)
    (decoded : steinerGraphSeedFieldsOfTape height graph (tape.take (steinerBitBudget graph.toFinset height))=some fields)
    (afterEarly : limit≤history.early.length) :
    let draws := fields.2.1.map (fun row => ((steinerVertexIndex (Fin n)).symm row.1,row.2))
    let hubs := (draws.map Prod.fst).toFinset
    (steinerUnaryLateHubReplayPurchaseRows height graph tape (steinerLateHubLegHistory graph.toFinset hubs history.hits) requests).toFinset =
      hubPreserver graph.toFinset hubs (requests.foldl (steinerPhaseStep early limit hubs) history).hits := by
  intro draws hubs
  have exactRows := steinerUnaryLateHubReplayRows_phase height graph tape early limit history requests adequate decoded afterEarly
  change steinerUnaryLateHubReplayRows height graph tape (steinerLateHubLegHistory graph.toFinset hubs history.hits) requests =
    steinerLateHubLegHistory graph.toFinset hubs (requests.foldl (steinerPhaseStep early limit hubs) history).hits at exactRows
  unfold steinerUnaryLateHubReplayPurchaseRows
  dsimp only
  rw [exactRows]
  exact steinerUnaryLateHubPurchaseRows_hit graph _ hubs

private def hubBatchThen {height : ℕ} {first middle last : (HubBatchHost height).Cfg} {x y : ℕ}
    (before : HubBatchRun first middle x) (after : HubBatchRun middle last y) : HubBatchRun first last (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ before after

private theorem hubBatchAtLow (replay : HubBatchReplayTapes) (buy : HubBatchBuyTapes) (scratch : HubBatchScratch)
    (i : Fin 468) : hubBatchTapes replay buy scratch (hubBatchLow i)=replay i := by
  simp [hubBatchTapes,hubBatchLow,Fin.castAddEmb_apply]

private theorem hubBatchAtMiddle (replay : HubBatchReplayTapes) (buy : HubBatchBuyTapes) (scratch : HubBatchScratch)
    (i : Fin 353) : hubBatchTapes replay buy scratch (hubBatchMiddle i)=buy i := by
  change Fin.addCases (motive := fun _ => HubBatchWord) replay
    (Fin.addCases (motive := fun _ => HubBatchWord) buy (hubBatchScratchFields scratch)) (Fin.natAdd 468 (Fin.castAdd 2 i))=_
  rw [Fin.addCases_right,Fin.addCases_left]

private theorem hubBatchAtScratch (replay : HubBatchReplayTapes) (buy : HubBatchBuyTapes) (scratch : HubBatchScratch)
    (i : Fin 2) : hubBatchTapes replay buy scratch (hubBatchScratch i)=hubBatchScratchFields scratch i := by
  change Fin.addCases (motive := fun _ => HubBatchWord) replay
    (Fin.addCases (motive := fun _ => HubBatchWord) buy (hubBatchScratchFields scratch)) (Fin.natAdd 468 (Fin.natAdd 353 i))=_
  rw [Fin.addCases_right,Fin.addCases_right]

private theorem hubBatchTapesExt (a b : HubBatchTapes)
    (low : ∀ i, a (hubBatchLow i)=b (hubBatchLow i)) (middle : ∀ i, a (hubBatchMiddle i)=b (hubBatchMiddle i))
    (scratch : ∀ i, a (hubBatchScratch i)=b (hubBatchScratch i)) : a=b := by
  funext p
  exact Fin.addCases (motive := fun p => a p=b p) low
    (fun i => Fin.addCases (motive := fun q => a (Fin.natAdd 468 q)=b (Fin.natAdd 468 q)) middle scratch i) p

private theorem hubBatchLowMiddle (i : Fin 468) (j : Fin 353) : hubBatchLow i≠hubBatchMiddle j := by
  intro equal
  have values : i.val=468+j.val := congrArg Fin.val equal
  omega
private theorem hubBatchLowScratch (i : Fin 468) (j : Fin 2) : hubBatchLow i≠hubBatchScratch j := by
  intro equal
  have values : i.val=468+(353+j.val) := congrArg Fin.val equal
  omega
private theorem hubBatchMiddleScratch (i : Fin 353) (j : Fin 2) : hubBatchMiddle i≠hubBatchScratch j := by
  intro equal
  have values : 468+i.val=468+(353+j.val) := congrArg Fin.val equal
  omega

private theorem hubBatchUpdateMiddle (replay : HubBatchReplayTapes) (buy : HubBatchBuyTapes)
    (scratch : HubBatchScratch) (i : Fin 353) (word : HubBatchWord) :
    Function.update (hubBatchTapes replay buy scratch) (hubBatchMiddle i) word=
      hubBatchTapes replay (Function.update buy i word) scratch := by
  apply hubBatchTapesExt
  · intro p
    simp only [Function.update_of_ne (hubBatchLowMiddle p i),hubBatchAtLow]
  · intro p
    by_cases same : p=i
    · subst p
      simp only [Function.update_self,hubBatchAtMiddle]
    · have apart : hubBatchMiddle p≠hubBatchMiddle i := fun e => same (hubBatchMiddle.injective e)
      simp only [Function.update_of_ne apart,hubBatchAtMiddle,Function.update_of_ne same]
  · intro p
    simp only [Function.update_of_ne (hubBatchMiddleScratch i p).symm,hubBatchAtScratch]

private def hubBatchNewScratch (scratch : HubBatchScratch) (i : Fin 2) (word : HubBatchWord) : HubBatchScratch :=
  if i=0 then {scratch with frame := word} else {scratch with flipped := word}

private theorem hubBatchUpdateScratch (replay : HubBatchReplayTapes) (buy : HubBatchBuyTapes)
    (scratch : HubBatchScratch) (i : Fin 2) (word : HubBatchWord) :
    Function.update (hubBatchTapes replay buy scratch) (hubBatchScratch i) word=
      hubBatchTapes replay buy (hubBatchNewScratch scratch i word) := by
  apply hubBatchTapesExt
  · intro p
    simp only [Function.update_of_ne (hubBatchLowScratch p i),hubBatchAtLow]
  · intro p
    simp only [Function.update_of_ne (hubBatchMiddleScratch p i),hubBatchAtMiddle]
  · intro p
    by_cases same : p=i
    · subst p
      rw [Function.update_self,hubBatchAtScratch]
      fin_cases i <;> rfl
    · have apart : hubBatchScratch p≠hubBatchScratch i := fun e => same (hubBatchScratch.injective e)
      simp only [Function.update_of_ne apart,hubBatchAtScratch]
      fin_cases p <;> fin_cases i <;> first | rfl | exact (same rfl).elim

private theorem hubBatchMountLow (replay : HubBatchReplayTapes) (buy : HubBatchBuyTapes) (scratch : HubBatchScratch) :
    StackIndexEmbedding.tapesAt hubBatchLow (fun i => (replay i).map id) (hubBatchTapes (fun _ => []) buy scratch)=
      hubBatchTapes replay buy scratch := by
  apply StackIndexEmbedding.tapesAt_map_id _ replay _ _ (fun i => (hubBatchAtLow replay buy scratch i).symm)
  intro p absent
  refine Fin.addCases (motive := fun p => (∀ i,hubBatchLow i≠p)→
    hubBatchTapes (fun _ => []) buy scratch p=hubBatchTapes replay buy scratch p) ?_ ?_ p absent
  · intro i none
    exact (none i rfl).elim
  · intro i _
    refine Fin.addCases (motive := fun j => hubBatchTapes (fun _ => []) buy scratch (Fin.natAdd 468 j)=
      hubBatchTapes replay buy scratch (Fin.natAdd 468 j)) ?_ ?_ i
    · intro j
      exact (hubBatchAtMiddle _ _ _ j).trans (hubBatchAtMiddle _ _ _ j).symm
    · intro j
      exact (hubBatchAtScratch _ _ _ j).trans (hubBatchAtScratch _ _ _ j).symm

private theorem hubBatchMountMiddle (replay : HubBatchReplayTapes) (buy : HubBatchBuyTapes) (scratch : HubBatchScratch) :
    StackIndexEmbedding.tapesAt hubBatchMiddle (fun i => (buy i).map id) (hubBatchTapes replay (fun _ => []) scratch)=
      hubBatchTapes replay buy scratch := by
  apply StackIndexEmbedding.tapesAt_map_id _ buy _ _ (fun i => (hubBatchAtMiddle replay buy scratch i).symm)
  intro p absent
  refine Fin.addCases (motive := fun p => (∀ i,hubBatchMiddle i≠p)→
    hubBatchTapes replay (fun _ => []) scratch p=hubBatchTapes replay buy scratch p) ?_ ?_ p absent
  · intro i _
    exact (hubBatchAtLow _ _ _ i).trans (hubBatchAtLow _ _ _ i).symm
  · intro i
    apply Fin.addCases (motive := fun j => (∀ k,hubBatchMiddle k≠Fin.natAdd 468 j)→
      hubBatchTapes replay (fun _ => []) scratch (Fin.natAdd 468 j)=hubBatchTapes replay buy scratch (Fin.natAdd 468 j)) ?_ ?_ i
    · intro j none
      exact (none j rfl).elim
    · intro j _
      exact (hubBatchAtScratch _ _ _ j).trans (hubBatchAtScratch _ _ _ j).symm

private noncomputable def hubBatchReplayRun {height n : ℕ} (graph : List (HubBatchArc n)) (tape : List Bool)
    (history : HubBatchHistory n) (requests : List (HubBatchArc n)) :
    let seed := steinerUnaryLateHubSeedPrefix graph tape
    let incoming := encodeSteinerUnaryCutRowStream history.1
    let outgoing := encodeSteinerUnaryCutRowStream history.2
    let queue := encodeSteinerUnaryCutRowStream requests
    let result := steinerUnaryLateHubReplayRows height graph tape history requests
    let last := steinerUnaryLateHubReplayHalted height seed (encodeSteinerUnaryCutRowStream result.1).reverse
      (encodeSteinerUnaryCutRowStream result.2).reverse
    HubBatchRun (steinerUnaryLateHubReplayPurchaseStart height queue seed incoming.reverse outgoing.reverse)
      (hubBatchCfg height (some (.copy .incoming)) last.stk (fun _ => []))
      ((steinerUnaryLateHubReplayClock height).eval (seed.length+incoming.length+outgoing.length+queue.length)) := by
  intro seed incoming outgoing queue result last
  let first := steinerUnaryLateHubReplayStart height queue seed incoming.reverse outgoing.reverse
  let empty := hubBatchTapes (fun _ => []) (fun _ => []) {}
  let mount := StackIndexEmbedding.mountedReturn hubBatchLow hubBatchReplayTag (.copy .incoming) empty
  have run := StackIndexEmbedding.mountedReturn_run hubBatchLow hubBatchReplayTag (.copy .incoming) empty
    (base := (HubBatchReplay height).m) (host := hubBatchProgram height) (fun _ => rfl)
    (steinerUnaryLateHubReplayMachine_run height graph tape history requests)
  have entered : mount first=steinerUnaryLateHubReplayPurchaseStart height queue seed incoming.reverse outgoing.reverse := by
    apply congrArg (fun t : HubBatchTapes =>
      (⟨some (HubBatchHost height).main,hubBatchInitial,t⟩ : (HubBatchHost height).Cfg))
    exact hubBatchMountLow first.stk _ _
  have returned : mount last=hubBatchCfg height (some (.copy .incoming)) last.stk (fun _ => []) := by
    apply congrArg (fun t : HubBatchTapes => (⟨some (.copy .incoming),hubBatchInitial,t⟩ : (HubBatchHost height).Cfg))
    exact hubBatchMountLow last.stk _ _
  change HubBatchRun (mount first) (mount last) _ at run
  rw [entered,returned] at run
  exact run

private def hubBatchCopyRun {height : ℕ} (kind : HubBatchCopySource) (state : HubBatchTapes) (word : HubBatchWord)
    (atSource : state (hubBatchSourcePort kind)=word) (scratch : state (hubBatchScratch 1)=[]) :
    HubBatchRun (height:=height) ⟨some (.copy kind),hubBatchInitial,state⟩
      ⟨some (hubBatchAfterCopy kind),hubBatchInitial,Function.update state (hubBatchDestinationPort kind)
        (word.reverse++state (hubBatchDestinationPort kind))⟩ (2*word.length+2) :=
  (hubBatchCopy kind).run (host := hubBatchProgram height) rfl rfl word state atSource scratch

private def hubBatchLegBank (left right : HubBatchWord) : HubBatchBuyTapes :=
  Function.update (Function.update (fun _ => []) 63 left) 236 right

set_option maxRecDepth 4096 in
private def hubBatchCopyLegs {height : ℕ} (replay : HubBatchReplayTapes) (left right : HubBatchWord)
    (savedLeft : replay 466=left.reverse) (savedRight : replay 467=right.reverse) :
    HubBatchRun (hubBatchCfg height (some (.copy .incoming)) replay (fun _ => []))
      (hubBatchCfg height (some (.copy .seed)) replay (hubBatchLegBank left right)) (2*left.length+2*right.length+4) := by
  let empty : HubBatchBuyTapes := fun _ => []
  let incoming := Function.update empty 63 left
  let start := hubBatchTapes replay empty {}
  let gotLeft := hubBatchTapes replay incoming {}
  have leftSrc : start (hubBatchSourcePort .incoming)=left.reverse :=
    (hubBatchAtLow _ _ _ 466).trans savedLeft
  have leftMove := hubBatchCopyRun (height:=height) .incoming start left.reverse leftSrc (hubBatchAtScratch _ _ _ 1)
  have rightSrc : gotLeft (hubBatchSourcePort .outgoing)=right.reverse :=
    (hubBatchAtLow _ _ _ 467).trans savedRight
  have rightMove := hubBatchCopyRun (height:=height) .outgoing gotLeft right.reverse rightSrc (hubBatchAtScratch _ _ _ 1)
  have leftDest : start (hubBatchMiddle 63)=[] := hubBatchAtMiddle _ _ _ 63
  have rightDest : gotLeft (hubBatchMiddle 236)=[] :=
    (hubBatchAtMiddle _ _ _ 236).trans (Function.update_of_ne (show (236 : Fin 353)≠63 by decide) _ _)
  change HubBatchRun (hubBatchCfg height (some (.copy .incoming)) replay empty)
    (⟨some (.copy .outgoing),hubBatchInitial,Function.update start (hubBatchMiddle 63)
      (left.reverse.reverse++start (hubBatchMiddle 63))⟩ : (HubBatchHost height).Cfg) (2*left.reverse.length+2) at leftMove
  change HubBatchRun (hubBatchCfg height (some (.copy .outgoing)) replay incoming)
    (⟨some (.copy .seed),hubBatchInitial,Function.update gotLeft (hubBatchMiddle 236)
      (right.reverse.reverse++gotLeft (hubBatchMiddle 236))⟩ : (HubBatchHost height).Cfg) (2*right.reverse.length+2) at rightMove
  simp only [leftDest,List.reverse_reverse,List.length_reverse,List.append_nil] at leftMove
  simp only [rightDest,List.reverse_reverse,List.length_reverse,List.append_nil] at rightMove
  rw [show Function.update start (hubBatchMiddle 63) left=gotLeft from hubBatchUpdateMiddle _ _ _ _ _] at leftMove
  rw [show Function.update gotLeft (hubBatchMiddle 236) right=hubBatchTapes replay (hubBatchLegBank left right) {}
    from hubBatchUpdateMiddle _ _ _ _ _] at rightMove
  have both := hubBatchThen leftMove rightMove
  refine ⟨both.toEvalsTo,both.steps_le_m.trans ?_⟩
  omega

private def hubBatchTapeTail (bits : List Bool) : HubBatchWord :=
  bits.map (fun bit => steinerGraphSeedWordSymbol (some bit))++[hubBatchDivider]

private theorem hubBatchGraphSafe {n : ℕ} (graph : List (HubBatchArc n)) :
    hubBatchDivider ∉ steinerUnarySccConnectorGraphWord graph := by
  change hubBatchDivider ∉ steinerUnaryOriginalLateGraph graph
  intro member
  rcases List.mem_map.mp member with ⟨symbol,_,equal⟩
  cases equal

set_option maxRecDepth 4096 in
private def hubBatchOpenGraph {height n : ℕ} (replay : HubBatchReplayTapes) (buy : HubBatchBuyTapes)
    (graph : List (HubBatchArc n)) (tape : List Bool) (saved : replay 464=steinerUnaryLateHubSeedPrefix graph tape)
    (vacant : buy 346=[]) :
    let seed := steinerUnaryLateHubSeedPrefix graph tape
    let raw := steinerUnarySccConnectorGraphWord graph
    HubBatchRun (hubBatchCfg height (some (.copy .seed)) replay buy)
      (hubBatchCfg height (some (.buy HubBatchBuy.main)) replay (Function.update buy 346 raw) {frame := hubBatchTapeTail tape})
      (2*seed.length+2*raw.length+4) := by
  intro seed raw
  let tail := hubBatchTapeTail tape
  let framed := raw++hubBatchDivider::tail
  let start := hubBatchTapes replay buy {}
  let framedTapes := hubBatchTapes replay buy {frame := framed}
  let reversedTapes := hubBatchTapes replay buy {frame := tail,flipped := raw.reverse}
  have seedAt : start (hubBatchSourcePort .seed)=seed := (hubBatchAtLow _ _ _ 464).trans saved
  have seedCopy := hubBatchCopyRun (height:=height) .seed start seed seedAt (hubBatchAtScratch _ _ _ 1)
  have old : start (hubBatchScratch 0)=[] := hubBatchAtScratch _ _ _ 0
  have frameEq : seed.reverse=framed := steinerUnaryLateHubSeedPrefix_reverse graph tape
  change HubBatchRun (hubBatchCfg height (some (.copy .seed)) replay buy)
    (⟨some .graph,hubBatchInitial,Function.update start (hubBatchScratch 0) (seed.reverse++start (hubBatchScratch 0))⟩ :
      (HubBatchHost height).Cfg) _ at seedCopy
  rw [old,List.append_nil,frameEq,
    show Function.update start (hubBatchScratch 0) framed=framedTapes from hubBatchUpdateScratch _ _ _ _ _] at seedCopy
  have safe : ∀ value ∈ raw, hubBatchTakeGraph.accept (some value)=true := by
    intro value present
    have apart : value≠hubBatchDivider := fun equal => hubBatchGraphSafe graph (equal ▸ present)
    simp [StackPrefixMove.accept,hubBatchTakeGraph,apart]
  have take := hubBatchTakeGraph.run (host:=hubBatchProgram height) rfl raw (hubBatchDivider::tail) framedTapes
    (hubBatchAtScratch _ _ _ 0) safe rfl
  change HubBatchRun (hubBatchCfg height (some .graph) replay buy {frame := framed})
    (⟨some .turn,hubBatchInitial,Function.update (Function.update framedTapes (hubBatchScratch 1)
      ([]++raw.reverse++framedTapes (hubBatchScratch 1))) (hubBatchScratch 0) tail⟩ : (HubBatchHost height).Cfg) _ at take
  have scratchEmpty : framedTapes (hubBatchScratch 1)=[] := hubBatchAtScratch _ _ _ 1
  simp only [List.nil_append,scratchEmpty,List.append_nil] at take
  have taking : Function.update (Function.update framedTapes (hubBatchScratch 1) raw.reverse) (hubBatchScratch 0) tail=reversedTapes :=
    (congrArg (fun stack : HubBatchTapes => Function.update stack (hubBatchScratch 0) tail)
      (hubBatchUpdateScratch replay buy {frame := framed} 1 raw.reverse)).trans
      (hubBatchUpdateScratch replay buy {frame := framed,flipped := raw.reverse} 0 tail)
  rw [taking] at take
  have turn := hubBatchTurnGraph.runAll (host:=hubBatchProgram height) rfl raw.reverse reversedTapes (hubBatchAtScratch _ _ _ 1) rfl
  change HubBatchRun (hubBatchCfg height (some .turn) replay buy {frame := tail,flipped := raw.reverse})
    (⟨some (.buy HubBatchBuy.main),hubBatchInitial,Function.update (Function.update reversedTapes (hubBatchMiddle 346)
      ([]++raw.reverse.reverse++reversedTapes (hubBatchMiddle 346))) (hubBatchScratch 1) []⟩ : (HubBatchHost height).Cfg)
    (raw.reverse.length+1) at turn
  have graphVacant : reversedTapes (hubBatchMiddle 346)=[] := (hubBatchAtMiddle _ _ _ 346).trans vacant
  simp only [List.nil_append,List.reverse_reverse,List.length_reverse,graphVacant,List.append_nil] at turn
  have placing : Function.update (Function.update reversedTapes (hubBatchMiddle 346) raw) (hubBatchScratch 1) []=
      hubBatchTapes replay (Function.update buy 346 raw) {frame := tail} :=
    (congrArg (fun stack : HubBatchTapes => Function.update stack (hubBatchScratch 1) [])
      (hubBatchUpdateMiddle replay buy {frame := tail,flipped := raw.reverse} 346 raw)).trans
      (hubBatchUpdateScratch _ _ _ 1 [])
  rw [placing] at turn
  have all := hubBatchThen (hubBatchThen seedCopy take) turn
  refine ⟨all.toEvalsTo,all.steps_le_m.trans ?_⟩
  omega

set_option maxRecDepth 4096 in
private theorem hubBatchInstallGraph (raw incoming outgoing : HubBatchWord) :
    Function.update (hubBatchLegBank incoming outgoing) 346 raw=(steinerUnaryLateHubPurchaseStart raw incoming outgoing []).stk := by
  rw [steinerUnaryLateHubPurchaseStart_stk]
  funext i
  by_cases atGraph : i=346
  · subst i
    rfl
  by_cases atIncoming : i=63
  · subst i
    rfl
  by_cases atOutgoing : i=236
  · subst i
    rfl
  by_cases atTail : i=52
  · subst i
    rfl
  simp only [hubBatchLegBank,Function.update_of_ne atGraph,Function.update_of_ne atIncoming,Function.update_of_ne atOutgoing,
    atGraph,atIncoming,atOutgoing,atTail,ite_false]

private noncomputable def hubBatchBuyRun {height n : ℕ} (graph left right : List (HubBatchArc n)) (replay : HubBatchReplayTapes)
    (scratch : HubBatchScratch) :
    let raw := steinerUnarySccConnectorGraphWord graph
    let a := encodeSteinerUnaryCutRowStream left
    let b := encodeSteinerUnaryCutRowStream right
    let first := steinerUnaryLateHubPurchaseStart raw a b []
    let last := steinerUnaryLateHubPurchaseFinal graph left right []
    HubBatchRun (hubBatchCfg height (some (.buy HubBatchBuy.main)) replay first.stk scratch)
      (hubBatchCfg height (some .finish) replay last.stk scratch)
      (steinerUnaryLateHubPurchaseClock.eval (raw.length+a.length+b.length)) := by
  intro raw a b first last
  let extra := hubBatchTapes replay (fun _ => []) scratch
  let mount := StackIndexEmbedding.mountedReturn hubBatchMiddle hubBatchBuyTag .finish extra
  have run := StackIndexEmbedding.mountedReturn_run hubBatchMiddle hubBatchBuyTag .finish extra
    (base := HubBatchBuy.m) (host := hubBatchProgram height) (fun _ => rfl) (steinerUnaryLateHubPurchaseMachine_run graph left right [])
  have enters : mount first=hubBatchCfg height (some (.buy HubBatchBuy.main)) replay first.stk scratch := by
    apply congrArg (fun t : HubBatchTapes => (⟨some (.buy HubBatchBuy.main),hubBatchInitial,t⟩ : (HubBatchHost height).Cfg))
    exact hubBatchMountMiddle replay first.stk scratch
  have returns : mount last=hubBatchCfg height (some .finish) replay last.stk scratch := by
    apply congrArg (fun t : HubBatchTapes => (⟨some .finish,hubBatchInitial,t⟩ : (HubBatchHost height).Cfg))
    exact hubBatchMountMiddle replay last.stk scratch
  change HubBatchRun (mount first) (mount last) _ at run
  rw [enters,returns] at run
  exact run

private theorem hubBatchPolynomialMono (p : Polynomial ℕ) : Monotone p.eval := by
  intro x y fits
  change p.eval x≤p.eval y
  rw [Polynomial.eval_eq_sum_range,Polynomial.eval_eq_sum_range]
  exact Finset.sum_le_sum fun _ _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left fits _)

/-- Charge the chronological replay and both final purchases at the original input size. -/
noncomputable def steinerUnaryLateHubReplayPurchaseClock (height : ℕ) : Polynomial ℕ :=
  let X : Polynomial ℕ := Polynomial.X
  steinerUnaryLateHubReplayClock height+steinerUnaryLateHubPurchaseClock.comp (Polynomial.C 4*X^2+Polynomial.C 2*X)+
    Polynomial.C 8*X^2+Polynomial.C 6*X+Polynomial.C 9

/-- The final replay histories, purchased original rows, and finite word tail. -/
noncomputable def steinerUnaryLateHubReplayPurchaseFinal {n : ℕ} (height : ℕ) (graph : List (HubBatchArc n)) (tape : List Bool)
    (history : HubBatchHistory n) (requests : List (HubBatchArc n)) : (HubBatchHost height).Cfg :=
  let result := steinerUnaryLateHubReplayRows height graph tape history requests
  let seed := steinerUnaryLateHubSeedPrefix graph tape
  let replay := steinerUnaryLateHubReplayHalted height seed (encodeSteinerUnaryCutRowStream result.1).reverse
    (encodeSteinerUnaryCutRowStream result.2).reverse
  let buy := steinerUnaryLateHubPurchaseFinal graph result.1 result.2 []
  steinerUnaryLateHubReplayPurchaseHalted height replay.stk buy.stk (hubBatchTapeTail tape)

set_option maxRecDepth 4096 in
/-- The joined original purchases can be read directly from tape 711. -/
theorem steinerUnaryLateHubReplayPurchaseFinal_rows {n : ℕ} (height : ℕ) (graph : List (HubBatchArc n)) (tape : List Bool)
    (history : HubBatchHistory n) (requests : List (HubBatchArc n)) :
    (steinerUnaryLateHubReplayPurchaseFinal height graph tape history requests).stk 711=
      encodeSteinerUnaryCutRowStream (steinerUnaryLateHubReplayPurchaseRows height graph tape history requests) := by
  let result := steinerUnaryLateHubReplayRows height graph tape history requests
  let replay := steinerUnaryLateHubReplayHalted height (steinerUnaryLateHubSeedPrefix graph tape)
    (encodeSteinerUnaryCutRowStream result.1).reverse (encodeSteinerUnaryCutRowStream result.2).reverse
  let buy := steinerUnaryLateHubPurchaseFinal graph result.1 result.2 []
  change hubBatchTapes replay.stk buy.stk {frame := hubBatchTapeTail tape} (hubBatchMiddle 243)=_
  rw [hubBatchAtMiddle]
  exact (steinerUnaryLateHubPurchaseFinal_archive graph result.1 result.2 []).2

set_option maxRecDepth 4096 in
/-- Replay the finite-seed hub phase and emit the exact joined purchases, starting from one saved graph and seed. -/
noncomputable def steinerUnaryLateHubReplayPurchaseMachine_run {n : ℕ} (height : ℕ) (graph : List (HubBatchArc n))
    (tape : List Bool) (history : HubBatchHistory n) (requests : List (HubBatchArc n)) :
    let seed := steinerUnaryLateHubSeedPrefix graph tape
    let incoming := encodeSteinerUnaryCutRowStream history.1
    let outgoing := encodeSteinerUnaryCutRowStream history.2
    let queue := encodeSteinerUnaryCutRowStream requests
    let size := seed.length+incoming.length+outgoing.length+queue.length
    HubBatchRun (steinerUnaryLateHubReplayPurchaseStart height queue seed incoming.reverse outgoing.reverse)
      (steinerUnaryLateHubReplayPurchaseFinal height graph tape history requests)
      ((steinerUnaryLateHubReplayPurchaseClock height).eval size) := by
  intro seed incoming outgoing queue size
  let result := steinerUnaryLateHubReplayRows height graph tape history requests
  let raw := steinerUnarySccConnectorGraphWord graph
  let left := encodeSteinerUnaryCutRowStream result.1
  let right := encodeSteinerUnaryCutRowStream result.2
  let replay := steinerUnaryLateHubReplayHalted height seed left.reverse right.reverse
  let bought := steinerUnaryLateHubPurchaseFinal graph result.1 result.2 []
  let tail := hubBatchTapeTail tape
  have ordered := hubBatchReplayRun (height:=height) graph tape history requests
  have archives := steinerUnaryLateHubReplayHalted_fields height seed left.reverse right.reverse
  have legs := hubBatchCopyLegs (height:=height) replay.stk left right archives.2.1 archives.2.2
  have vacant : hubBatchLegBank left right 346=[] := rfl
  have graphCopy := hubBatchOpenGraph (height:=height) replay.stk (hubBatchLegBank left right) graph tape archives.1 vacant
  have installed := hubBatchInstallGraph raw left right
  change HubBatchRun (hubBatchCfg height (some (.copy .seed)) replay.stk (hubBatchLegBank left right))
    (hubBatchCfg height (some (.buy HubBatchBuy.main)) replay.stk (Function.update (hubBatchLegBank left right) 346 raw)
      {frame := tail}) (2*seed.length+2*raw.length+4) at graphCopy
  rw [installed] at graphCopy
  have purchase := hubBatchBuyRun (height:=height) graph result.1 result.2 replay.stk {frame := tail}
  have done : HubBatchRun (hubBatchCfg height (some .finish) replay.stk bought.stk {frame := tail})
      (steinerUnaryLateHubReplayPurchaseFinal height graph tape history requests) 1 := ⟨⟨1,rfl⟩,le_rfl⟩
  have run := hubBatchThen (hubBatchThen (hubBatchThen (hubBatchThen ordered legs) graphCopy) purchase) done
  have rawFits : raw.length≤seed.length := by
    have stored := congrArg List.length (steinerUnaryLateHubSeedPrefix_reverse graph tape)
    change seed.reverse.length=(raw++hubBatchDivider::tail).length at stored
    simp only [List.length_reverse,List.length_append,List.length_cons] at stored
    omega
  have nFits : n≤size := by
    have width : raw.length=n+1+(encodeSteinerUnaryCutRowStream graph).length := steinerUnarySccConnectorGraphWord_length graph
    dsimp only [size]
    omega
  have count : requests.length≤queue.length := by
    simpa only [queue,encodeSteinerUnaryCutRowStream,List.length_map] using
      steinerUnaryArcRows_count_le_frame (requests.map steinerUnaryArcValues)
  have countFits : requests.length≤size := by dsimp only [size]; omega
  have growth : left.length+right.length ≤ incoming.length+outgoing.length+4*n*requests.length :=
    steinerUnaryLateHubReplayRows_encoded_length_le height graph tape history requests
  have product : 4*n*requests.length≤4*size^2 := by
    calc
      _ ≤ (4*size)*size := Nat.mul_le_mul (Nat.mul_le_mul_left 4 nFits) countFits
      _ = _ := by simp only [pow_two,Nat.mul_assoc]
  have clockFits : raw.length+left.length+right.length≤4*size^2+2*size := by dsimp only [size] at *; omega
  have buys : steinerUnaryLateHubPurchaseClock.eval (raw.length+left.length+right.length)≤
      steinerUnaryLateHubPurchaseClock.eval (4*size^2+2*size) := hubBatchPolynomialMono _ clockFits
  have overhead : 2*left.length+2*right.length+4+(2*seed.length+2*raw.length+4)+1≤8*size^2+6*size+9 := by
    dsimp only [size] at *
    omega
  refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
  change (steinerUnaryLateHubReplayClock height).eval size+(2*left.length+2*right.length+4)+
    (2*seed.length+2*raw.length+4)+steinerUnaryLateHubPurchaseClock.eval (raw.length+left.length+right.length)+1≤_
  simp only [steinerUnaryLateHubReplayPurchaseClock,Polynomial.eval_add,Polynomial.eval_comp,Polynomial.eval_mul,
    Polynomial.eval_C,Polynomial.eval_X,Polynomial.eval_pow]
  omega

end OnlineReachabilityPreservers
