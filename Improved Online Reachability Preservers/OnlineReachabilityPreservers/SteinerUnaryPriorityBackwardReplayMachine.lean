import OnlineReachabilityPreservers.SteinerUnaryPriorityForwardReplayMachine
import OnlineReachabilityPreservers.SteinerUnarySccSwapRowsMachine

/-! Run chronological backward growth by transposing arcs and request endpoints. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev PriorityBackwardArc (n : ℕ) := Fin n × Fin n
private abbrev PriorityBackwardSymbol := SteinerGraphSeedStartSymbol
private abbrev PriorityBackwardWord := List PriorityBackwardSymbol
private abbrev PriorityBackwardGraph := steinerUnaryReverseGraphMachine
private abbrev PriorityBackwardRows := steinerUnarySccSwapRowsMachine
private abbrev PriorityBackwardReplay := steinerUnaryPriorityForwardReplayMachine
private def priorityBackwardDivider : PriorityBackwardSymbol := steinerGraphSeedEarlyDivider

private instance : DecidableEq PriorityBackwardSymbol :=
  inferInstanceAs (DecidableEq (Unit ⊕ (Bool ⊕ (Bool ⊕ Option Bool))))
private instance : Fintype PriorityBackwardSymbol := PriorityBackwardReplay.Γk₀Fin
private instance : Fintype PriorityBackwardGraph.Λ := PriorityBackwardGraph.ΛFin
private instance : Fintype PriorityBackwardGraph.σ := PriorityBackwardGraph.σFin
private instance : Fintype PriorityBackwardRows.Λ := PriorityBackwardRows.ΛFin
private instance : Fintype PriorityBackwardRows.σ := PriorityBackwardRows.σFin
private instance : Fintype PriorityBackwardReplay.Λ := PriorityBackwardReplay.ΛFin
private instance : Fintype PriorityBackwardReplay.σ := PriorityBackwardReplay.σFin

/-- Algorithm 2 adds the chosen backward-growth path to the purchased graph. -/
noncomputable def steinerUnaryPriorityBackwardEdgeStep {n : ℕ} (G H : Arcs (Fin n)) (d : PriorityBackwardArc n) : Arcs (Fin n) :=
  H ∪ ((backwardPath G H d.1 d.2).getD []).toFinset

private theorem priorityBackwardReflectStep {n : ℕ} (G H : Arcs (Fin n)) (d : PriorityBackwardArc n) :
    reverseArcs (forwardStep (reverseArcs G) (reverseArcs H) d.swap)=steinerUnaryPriorityBackwardEdgeStep G H d := by
  unfold steinerUnaryPriorityBackwardEdgeStep forwardStep
  have union (A B : Arcs (Fin n)) : reverseArcs (A∪B)=reverseArcs A∪reverseArcs B := by
    simp only [reverseArcs,Finset.image_union]
  rw [union,reverseArcs_reverseArcs]
  unfold forwardEdges backwardPath
  change H ∪ reverseArcs ((forwardPath (reverseArcs G) (reverseArcs H) d.2 d.1).getD []).toFinset = _
  cases path : forwardPath (reverseArcs G) (reverseArcs H) d.2 d.1 with
  | none => simp [reverseArcs]
  | some arcs => simp [reverseArcList_toFinset]

private theorem priorityBackwardReflectReplay {n : ℕ} (G H : Arcs (Fin n)) (requests : List (PriorityBackwardArc n)) :
    reverseArcs ((requests.map Prod.swap).foldl (forwardStep (reverseArcs G)) (reverseArcs H))=
      requests.foldl (steinerUnaryPriorityBackwardEdgeStep G) H := by
  induction requests generalizing H with
  | nil => exact reverseArcs_reverseArcs H
  | cons request rest ih =>
    let next := forwardStep (reverseArcs G) (reverseArcs H) request.swap
    change reverseArcs ((rest.map Prod.swap).foldl (forwardStep (reverseArcs G)) next)=
      rest.foldl (steinerUnaryPriorityBackwardEdgeStep G) (steinerUnaryPriorityBackwardEdgeStep G H request)
    calc
      _ = reverseArcs ((rest.map Prod.swap).foldl (forwardStep (reverseArcs G)) (reverseArcs (reverseArcs next))) := by
        rw [reverseArcs_reverseArcs]
      _ = rest.foldl (steinerUnaryPriorityBackwardEdgeStep G) (reverseArcs next) := ih _
      _ = _ := by rw [show reverseArcs next=_ from priorityBackwardReflectStep G H request]

/-- Store the final purchased rows with their original arc directions. -/
noncomputable def steinerUnaryPriorityBackwardReplay {n : ℕ} (graph old requests : List (PriorityBackwardArc n)) :
    List (PriorityBackwardArc n) :=
  (steinerUnaryPriorityForwardReplay (graph.map Prod.swap) (old.map Prod.swap) (requests.map Prod.swap)).map Prod.swap

/-- With duplicate-free history, the result represents the edge set bought by Algorithm 2. -/
theorem steinerUnaryPriorityBackwardReplay_spec {n : ℕ} (graph old requests : List (PriorityBackwardArc n)) (unique : old.Nodup) :
    (steinerUnaryPriorityBackwardReplay graph old requests).Nodup ∧
      (steinerUnaryPriorityBackwardReplay graph old requests).toFinset=
        requests.foldl (steinerUnaryPriorityBackwardEdgeStep graph.toFinset) old.toFinset := by
  have reversed := steinerUnaryPriorityForwardReplay_spec (graph.map Prod.swap) (old.map Prod.swap) (requests.map Prod.swap)
    (unique.map Prod.swap_injective)
  refine ⟨reversed.1.map Prod.swap_injective,?_⟩
  rw [steinerUnaryPriorityBackwardReplay,reverseArcList_toFinset,reversed.2,reverseArcList_toFinset,reverseArcList_toFinset]
  exact priorityBackwardReflectReplay graph.toFinset old.toFinset requests

private inductive PriorityBackwardSwap where
  | old | requests | result
  deriving DecidableEq
private instance : Fintype PriorityBackwardSwap where
  elems := {.old,.requests,.result}
  complete phase := by cases phase <;> decide

private inductive PriorityBackwardMove where
  | separate | order | stash | queue
  deriving DecidableEq
private instance : Fintype PriorityBackwardMove where
  elems := {.separate,.order,.stash,.queue}
  complete phase := by cases phase <;> decide

private inductive PriorityBackwardLabel where
  | graph (restore : Bool) (state : PriorityBackwardGraph.Λ)
  | rows (stage : PriorityBackwardSwap) (state : PriorityBackwardRows.Λ)
  | move (stage : PriorityBackwardMove)
  | mark
  | replay (state : PriorityBackwardReplay.Λ)
  | finish
  deriving Fintype

private abbrev PriorityBackwardRegister := Option PriorityBackwardSymbol × PriorityBackwardGraph.σ × PriorityBackwardRows.σ × PriorityBackwardReplay.σ
private abbrev PriorityBackwardCode := StackMachineTag.Program (Fin 99) PriorityBackwardSymbol PriorityBackwardLabel PriorityBackwardRegister
private def priorityBackwardInitial : PriorityBackwardRegister :=
  (none,PriorityBackwardGraph.initialState,PriorityBackwardRows.initialState,PriorityBackwardReplay.initialState)
private def priorityBackwardRecord (seen : Option PriorityBackwardSymbol) : PriorityBackwardRegister := (seen,priorityBackwardInitial.2)

private def priorityBackwardGraphAfter : Bool → PriorityBackwardLabel
  | false => .rows .old PriorityBackwardRows.main
  | true => .rows .result PriorityBackwardRows.main
private def priorityBackwardSwapAfter : PriorityBackwardSwap → PriorityBackwardLabel
  | .old => .move .separate
  | .requests => .move .stash
  | .result => .finish

private def priorityBackwardSwapPort : PriorityBackwardSwap → Fin 99
  | .requests => 96
  | _ => 8

private def priorityBackwardTransferSource : PriorityBackwardMove → Fin 99
  | .separate => 94
  | .stash => 96
  | _ => 95
private def priorityBackwardTransferDestination : PriorityBackwardMove → Fin 99
  | .separate | .stash => 95
  | .order => 96
  | .queue => 94
private def priorityBackwardTransferAfter : PriorityBackwardMove → PriorityBackwardLabel
  | .separate => .move .order
  | .order => .rows .requests PriorityBackwardRows.main
  | .stash => .mark
  | .queue => .replay PriorityBackwardReplay.main

private def priorityBackwardTransfer (stage : PriorityBackwardMove) :
    StackPrefixMove (Fin 99) PriorityBackwardSymbol PriorityBackwardLabel PriorityBackwardRegister where
  source := priorityBackwardTransferSource stage
  destination := priorityBackwardTransferDestination stage
  apart := by cases stage <;> decide
  delimiter := if stage=.separate then some priorityBackwardDivider else none
  insert := []
  again := .move stage
  after := some (priorityBackwardTransferAfter stage)
  initial := priorityBackwardInitial
  record := priorityBackwardRecord
  read := Prod.fst
  read_record _ := rfl

private def priorityBackwardSmallPorts (first : Fin 99) (p : Fin 3) : Fin 99 := ![first,97,98] p
private def priorityBackwardSmallSlots (first : Fin 99) (beforeScratch : first.val<97) : Fin 3 ↪ Fin 99 where
  toFun := priorityBackwardSmallPorts first
  inj' := by
    intro a b same
    fin_cases a <;> fin_cases b <;> first | rfl | exact False.elim (by
      have values := congrArg Fin.val same
      change _ at values
      simp [priorityBackwardSmallPorts] at values <;> omega)

private def priorityBackwardGraphSlots := priorityBackwardSmallSlots 36 (by decide)
private def priorityBackwardRowsSlots (stage : PriorityBackwardSwap) :=
  priorityBackwardSmallSlots (priorityBackwardSwapPort stage) (by cases stage <;> decide)

private def priorityBackwardReplaySlots : Fin 95 ↪ Fin 99 where
  toFun p := ⟨p.val,p.isLt.trans (by decide)⟩
  inj' := fun _ _ eq => Fin.ext (congrArg (Fin.val : Fin 99 → ℕ) eq)

private def priorityBackwardGraphTag (restore : Bool) : StackMachineTag SteinerUnaryCappedRowsSymbol PriorityBackwardSymbol
    PriorityBackwardGraph.Λ PriorityBackwardLabel PriorityBackwardGraph.σ PriorityBackwardRegister where
  writeSymbol := fun token => Sum.inr (Sum.inr token)
  readSymbol
    | .inr (.inr token) => some token
    | _ => none
  writeRegister s := (none,s,PriorityBackwardRows.initialState,PriorityBackwardReplay.initialState)
  readRegister := fun s => s.2.1
  writeLabel := .graph restore
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def priorityBackwardRowsTag (stage : PriorityBackwardSwap) : StackMachineTag PriorityBackwardSymbol PriorityBackwardSymbol
    PriorityBackwardRows.Λ PriorityBackwardLabel PriorityBackwardRows.σ PriorityBackwardRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister s := (none,PriorityBackwardGraph.initialState,s,PriorityBackwardReplay.initialState)
  readRegister := fun s => s.2.2.1
  writeLabel := .rows stage
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def priorityBackwardReplayTag : StackMachineTag PriorityBackwardSymbol PriorityBackwardSymbol
    PriorityBackwardReplay.Λ PriorityBackwardLabel PriorityBackwardReplay.σ PriorityBackwardRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister s := (none,PriorityBackwardGraph.initialState,PriorityBackwardRows.initialState,s)
  readRegister := fun s => s.2.2.2
  writeLabel := .replay
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def priorityBackwardProgram : PriorityBackwardLabel → PriorityBackwardCode
  | .graph restore state => StackIndexEmbedding.statement priorityBackwardGraphSlots <|
      (priorityBackwardGraphTag restore).returningStatement (priorityBackwardGraphAfter restore) (PriorityBackwardGraph.m state)
  | .rows stage state => StackIndexEmbedding.statement (priorityBackwardRowsSlots stage) <|
      (priorityBackwardRowsTag stage).returningStatement (priorityBackwardSwapAfter stage) (PriorityBackwardRows.m state)
  | .move stage => (priorityBackwardTransfer stage).code
  | .mark => push 94 (fun _ => priorityBackwardDivider) (goto fun _ => .move .queue)
  | .replay state => StackIndexEmbedding.statement priorityBackwardReplaySlots <|
      priorityBackwardReplayTag.returningStatement (.graph true PriorityBackwardGraph.main) (PriorityBackwardReplay.m state)
  | .finish => halt

/-- Swap both graph directions and every request, execute native forward growth, then restore the directions. -/
abbrev steinerUnaryPriorityBackwardReplayMachine : FinTM2 where
  K := Fin 99
  k₀ := 94
  k₁ := 8
  Γ _ := PriorityBackwardSymbol
  Λ := PriorityBackwardLabel
  σ := PriorityBackwardRegister
  m := priorityBackwardProgram
  main := .graph false PriorityBackwardGraph.main
  initialState := priorityBackwardInitial

private abbrev PriorityBackwardHost := steinerUnaryPriorityBackwardReplayMachine
private abbrev PriorityBackwardTapes := Fin 99 → PriorityBackwardWord
private structure PriorityBackwardFields where
  old : PriorityBackwardWord := []
  raw : PriorityBackwardWord := []
  queue : PriorityBackwardWord := []
  reversed : PriorityBackwardWord := []
  requests : PriorityBackwardWord := []

private def priorityBackwardTapes (f : PriorityBackwardFields) : PriorityBackwardTapes := fun p =>
  if p=8 then f.old else if p=36 then f.raw else if p=94 then f.queue else if p=95 then f.reversed
  else if p=96 then f.requests else []
private def priorityBackwardCfg (label : Option PriorityBackwardLabel) (f : PriorityBackwardFields) : PriorityBackwardHost.Cfg :=
  ⟨label,priorityBackwardInitial,priorityBackwardTapes f⟩
private abbrev PriorityBackwardRun (first last : PriorityBackwardHost.Cfg) (ticks : ℕ) :=
  EvalsToInTime PriorityBackwardHost.step first (some last) ticks

/-- Accept the original graph and purchased arc directions with an ordered demand frame. -/
def steinerUnaryPriorityBackwardReplayStart (raw old queue : PriorityBackwardWord) : PriorityBackwardHost.Cfg :=
  priorityBackwardCfg (some (.graph false PriorityBackwardGraph.main)) {old,raw,queue}

/-- Save the original graph, the updated purchased arcs and the original suffix. -/
def steinerUnaryPriorityBackwardReplayHalted (raw updated suffix : PriorityBackwardWord) : PriorityBackwardHost.Cfg :=
  priorityBackwardCfg none {old := updated,raw,queue := suffix}

private def priorityBackwardOne {first last : PriorityBackwardHost.Cfg} (step : PriorityBackwardHost.step first=some last) :
    PriorityBackwardRun first last 1 := ⟨⟨1,step⟩,le_rfl⟩
private def priorityBackwardThen {first middle last : PriorityBackwardHost.Cfg} {x y : ℕ}
    (before : PriorityBackwardRun first middle x) (after : PriorityBackwardRun middle last y) :
    PriorityBackwardRun first last (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ before after

private theorem priorityBackwardSetRaw (f : PriorityBackwardFields) (word : PriorityBackwardWord) :
    Function.update (priorityBackwardTapes f) 36 word=priorityBackwardTapes {f with raw := word} := by
  funext p
  by_cases same : p=36
  · subst p
    rfl
  · simp [priorityBackwardTapes,same]

private theorem priorityBackwardSetOld (f : PriorityBackwardFields) (word : PriorityBackwardWord) :
    Function.update (priorityBackwardTapes f) 8 word=priorityBackwardTapes {f with old := word} := by
  funext p
  by_cases same : p=8
  · subst p
    rfl
  · simp [priorityBackwardTapes,same]

private theorem priorityBackwardSetQueue (f : PriorityBackwardFields) (word : PriorityBackwardWord) :
    Function.update (priorityBackwardTapes f) 94 word=priorityBackwardTapes {f with queue := word} := by
  funext p
  by_cases same : p=94
  · subst p
    rfl
  · simp [priorityBackwardTapes,same]

private theorem priorityBackwardSetReversed (f : PriorityBackwardFields) (word : PriorityBackwardWord) :
    Function.update (priorityBackwardTapes f) 95 word=priorityBackwardTapes {f with reversed := word} := by
  funext p
  by_cases same : p=95
  · subst p
    rfl
  · simp [priorityBackwardTapes,same]

private theorem priorityBackwardSetRequests (f : PriorityBackwardFields) (word : PriorityBackwardWord) :
    Function.update (priorityBackwardTapes f) 96 word=priorityBackwardTapes {f with requests := word} := by
  funext p
  by_cases same : p=96
  · subst p
    rfl
  · simp [priorityBackwardTapes,same]

private def priorityBackwardStageRows (stage : PriorityBackwardSwap) (f : PriorityBackwardFields) (word : PriorityBackwardWord) :
    PriorityBackwardFields :=
  match stage with
  | .requests => {f with requests := word}
  | .old | .result => {f with old := word}

private theorem priorityBackwardSetRows (stage : PriorityBackwardSwap) (f : PriorityBackwardFields) (word : PriorityBackwardWord) :
    Function.update (priorityBackwardTapes (priorityBackwardStageRows stage f [])) (priorityBackwardSwapPort stage) word =
      priorityBackwardTapes (priorityBackwardStageRows stage f word) := by
  cases stage
  · exact priorityBackwardSetOld {f with old := []} word
  · exact priorityBackwardSetRequests {f with requests := []} word
  · exact priorityBackwardSetOld {f with old := []} word

private noncomputable def priorityBackwardFlipGraph {n : ℕ} (graph : List (PriorityBackwardArc n))
    (f : PriorityBackwardFields) (restore : Bool) :
    let raw := steinerUnarySccConnectorGraphWord graph
    let swapped := steinerUnarySccConnectorGraphWord (graph.map Prod.swap)
    PriorityBackwardRun (priorityBackwardCfg (some (.graph restore PriorityBackwardGraph.main)) {f with raw})
      (priorityBackwardCfg (some (priorityBackwardGraphAfter restore)) {f with raw := swapped}) (3*raw.length+2) := by
  intro raw swapped
  let request : SteinerUnaryGraphQueryFrame := (n,graph.map steinerUnaryArcValues)
  let input := encodeSteinerUnaryReverseGraph request
  let answer := steinerUnaryReverseGraphAnswer request
  let next := priorityBackwardGraphAfter restore
  let tag := priorityBackwardGraphTag restore
  let extra := priorityBackwardTapes {f with raw := []}
  have active := StackIndexEmbedding.mountedReturn_mappedSingleton priorityBackwardGraphSlots tag next extra
    (fun i => by fin_cases i <;> rfl) (initList PriorityBackwardGraph input) PriorityBackwardGraph.k₀ input
    (.graph restore PriorityBackwardGraph.main) priorityBackwardInitial rfl rfl (fun _ => rfl)
  have pass := StackIndexEmbedding.mountedReturn_mappedSingleton priorityBackwardGraphSlots tag next extra
    (fun i => by fin_cases i <;> rfl) (haltList PriorityBackwardGraph answer) PriorityBackwardGraph.k₁ answer next
    priorityBackwardInitial rfl rfl (fun _ => rfl)
  have flip := StackIndexEmbedding.mountedReturn_run priorityBackwardGraphSlots tag next extra
    (base := PriorityBackwardGraph.m) (host := priorityBackwardProgram) (fun _ => rfl) (steinerUnaryReverseGraphMachine_run request)
  rw [active,pass] at flip
  have sameRaw : input.map tag.writeSymbol=raw := rfl
  have sameSwapped : answer.map tag.writeSymbol=swapped := by
    rw [show answer=encodeSteinerUnaryGraphHopCodes (graph.map Prod.swap) from steinerUnaryReverseGraphAnswer_fin graph]
    rfl
  have size : input.length=raw.length := by rw [←sameRaw,List.length_map]
  change PriorityBackwardRun ⟨some (.graph restore PriorityBackwardGraph.main),priorityBackwardInitial,
      Function.update extra 36 (input.map tag.writeSymbol)⟩
    ⟨some next,priorityBackwardInitial,Function.update extra 36 (answer.map tag.writeSymbol)⟩ (3*input.length+2) at flip
  rw [sameRaw,sameSwapped,size] at flip
  simpa only [extra,priorityBackwardSetRaw,priorityBackwardCfg] using flip

private noncomputable def priorityBackwardFlipRows {n : ℕ} (rows : List (PriorityBackwardArc n))
    (f : PriorityBackwardFields) (stage : PriorityBackwardSwap) :
    let pairs := encodeSteinerUnaryCutRowStream rows
    let flipped := encodeSteinerUnaryCutRowStream (rows.map Prod.swap)
    PriorityBackwardRun (priorityBackwardCfg (some (.rows stage PriorityBackwardRows.main)) (priorityBackwardStageRows stage f pairs))
      (priorityBackwardCfg (some (priorityBackwardSwapAfter stage)) (priorityBackwardStageRows stage f flipped))
      (steinerUnarySccSwapRowsClock.eval pairs.length) := by
  intro pairs flipped
  let next := priorityBackwardSwapAfter stage
  let slot := priorityBackwardSwapPort stage
  let tag := priorityBackwardRowsTag stage
  let extra := priorityBackwardTapes (priorityBackwardStageRows stage f [])
  have empty (i : Fin 3) : extra (priorityBackwardRowsSlots stage i)=[] := by cases stage <;> fin_cases i <;> rfl
  have ready := StackIndexEmbedding.mountedReturn_mappedSingleton (priorityBackwardRowsSlots stage) tag next extra
    empty (initList PriorityBackwardRows pairs) PriorityBackwardRows.k₀ pairs
    (.rows stage PriorityBackwardRows.main) priorityBackwardInitial rfl rfl (fun _ => rfl)
  have done := StackIndexEmbedding.mountedReturn_mappedSingleton (priorityBackwardRowsSlots stage) tag next extra
    empty (haltList PriorityBackwardRows flipped) PriorityBackwardRows.k₁ flipped next priorityBackwardInitial rfl rfl (fun _ => rfl)
  have flip := StackIndexEmbedding.mountedReturn_run (priorityBackwardRowsSlots stage) tag next extra
    (base := PriorityBackwardRows.m) (host := priorityBackwardProgram) (fun _ => rfl) (steinerUnarySccSwapRowsMachine_run rows)
  rw [ready,done] at flip
  change PriorityBackwardRun ⟨some (.rows stage PriorityBackwardRows.main),priorityBackwardInitial,
      Function.update extra slot (pairs.map id)⟩
    ⟨some next,priorityBackwardInitial,Function.update extra slot (flipped.map id)⟩ _ at flip
  simpa only [extra,slot,List.map_id,priorityBackwardSetRows,priorityBackwardCfg] using flip

private theorem priorityBackwardNoDivider {n : ℕ} (rows : List (PriorityBackwardArc n)) :
    priorityBackwardDivider ∉ encodeSteinerUnaryCutRowStream rows := by
  simp only [encodeSteinerUnaryCutRowStream,List.mem_map,not_exists]
  intro token bad
  have eq := bad.2
  cases token <;> cases eq

private def priorityBackwardExtract {n : ℕ} (requests : List (PriorityBackwardArc n))
    (raw old suffix : PriorityBackwardWord) :
    let rows := encodeSteinerUnaryCutRowStream requests
    PriorityBackwardRun (priorityBackwardCfg (some (.move .separate)) {old,raw,queue := encodeSteinerUnaryPriorityForwardRequests requests suffix})
      (priorityBackwardCfg (some (.rows .requests PriorityBackwardRows.main)) {old,raw,queue := suffix,requests := rows})
      (2*rows.length+2) := by
  intro rows
  let start : PriorityBackwardFields := {old,raw,queue := encodeSteinerUnaryPriorityForwardRequests requests suffix}
  let found : PriorityBackwardFields := {old,raw,queue := suffix,reversed := rows.reverse}
  have reverse := (priorityBackwardTransfer .separate).run (host := priorityBackwardProgram) rfl rows (priorityBackwardDivider::suffix)
    (priorityBackwardTapes start) rfl (by
      intro token mem
      have ne : token≠priorityBackwardDivider := fun eq => priorityBackwardNoDivider requests (eq ▸ mem)
      simp [StackPrefixMove.accept,priorityBackwardTransfer,ne]) rfl
  change PriorityBackwardRun (priorityBackwardCfg (some (.move .separate)) start)
    ⟨some (.move .order),priorityBackwardInitial,Function.update
      (Function.update (priorityBackwardTapes start) 95 ([]++rows.reverse++[])) 94 suffix⟩ (rows.length+1) at reverse
  simp only [List.nil_append,List.append_nil,priorityBackwardSetReversed,priorityBackwardSetQueue] at reverse
  have reorder := (priorityBackwardTransfer .order).runAll (host := priorityBackwardProgram) rfl rows.reverse (priorityBackwardTapes found) rfl rfl
  change PriorityBackwardRun (priorityBackwardCfg (some (.move .order)) found)
    ⟨some (.rows .requests PriorityBackwardRows.main),priorityBackwardInitial,Function.update
      (Function.update (priorityBackwardTapes found) 96 ([]++rows.reverse.reverse++[])) 95 []⟩ (rows.reverse.length+1) at reorder
  simp only [List.nil_append,List.append_nil,List.reverse_reverse,List.length_reverse,priorityBackwardSetRequests,priorityBackwardSetReversed] at reorder
  have both := priorityBackwardThen reverse reorder
  exact ⟨both.toEvalsTo,both.steps_le_m.trans (by omega)⟩

private def priorityBackwardFrame {n : ℕ} (requests : List (PriorityBackwardArc n)) (raw old suffix : PriorityBackwardWord) :
    let rows := encodeSteinerUnaryCutRowStream requests
    PriorityBackwardRun (priorityBackwardCfg (some (.move .stash)) {old,raw,queue := suffix,requests := rows})
      (priorityBackwardCfg (some (.replay PriorityBackwardReplay.main)) {old,raw,queue := encodeSteinerUnaryPriorityForwardRequests requests suffix})
      (2*rows.length+3) := by
  intro rows
  let begin : PriorityBackwardFields := {old,raw,queue := suffix,requests := rows}
  let buffered : PriorityBackwardFields := {old,raw,queue := suffix,reversed := rows.reverse}
  let marked := {buffered with queue := priorityBackwardDivider::suffix}
  have stash := (priorityBackwardTransfer .stash).runAll (host := priorityBackwardProgram) rfl rows (priorityBackwardTapes begin) rfl rfl
  change PriorityBackwardRun (priorityBackwardCfg (some (.move .stash)) begin)
    ⟨some .mark,priorityBackwardInitial,Function.update
      (Function.update (priorityBackwardTapes begin) 95 ([]++rows.reverse++[])) 96 []⟩ (rows.length+1) at stash
  simp only [List.nil_append,List.append_nil,priorityBackwardSetReversed,priorityBackwardSetRequests] at stash
  have mark : PriorityBackwardRun (priorityBackwardCfg (some .mark) buffered) (priorityBackwardCfg (some (.move .queue)) marked) 1 := by
    apply priorityBackwardOne
    change some (⟨some (.move .queue),priorityBackwardInitial,Function.update
      (priorityBackwardTapes buffered) 94 (priorityBackwardDivider::suffix)⟩ : PriorityBackwardHost.Cfg)=_
    rw [priorityBackwardSetQueue]
    rfl
  have reorder := (priorityBackwardTransfer .queue).runAll (host := priorityBackwardProgram) rfl rows.reverse (priorityBackwardTapes marked) rfl rfl
  change PriorityBackwardRun (priorityBackwardCfg (some (.move .queue)) marked)
    ⟨some (.replay PriorityBackwardReplay.main),priorityBackwardInitial,Function.update
      (Function.update (priorityBackwardTapes marked) 94 ([]++rows.reverse.reverse++priorityBackwardDivider::suffix)) 95 []⟩
    (rows.reverse.length+1) at reorder
  simp only [List.nil_append,List.reverse_reverse,List.length_reverse,priorityBackwardSetQueue,priorityBackwardSetReversed] at reorder
  have all := priorityBackwardThen (priorityBackwardThen stash mark) reorder
  exact ⟨all.toEvalsTo,all.steps_le_m.trans (by omega)⟩

private theorem priorityBackwardReplayTapes (f : PriorityBackwardFields) (t : Fin 95 → PriorityBackwardWord)
    (atSlots : ∀ i, t i=priorityBackwardTapes f (priorityBackwardReplaySlots i)) :
    StackIndexEmbedding.tapesAt priorityBackwardReplaySlots (fun i => (t i).map id)
      (priorityBackwardTapes {reversed := f.reversed,requests := f.requests})=priorityBackwardTapes f := by
  funext p
  by_cases low : p.val<95
  · let i : Fin 95 := ⟨p.val,low⟩
    have same : priorityBackwardReplaySlots i=p := Fin.ext rfl
    rw [←same,StackIndexEmbedding.tapesAt_image,List.map_id,atSlots]
  · have outside (i : Fin 95) : priorityBackwardReplaySlots i≠p := by
      intro same
      apply low
      rw [←same]
      exact i.isLt
    rw [StackIndexEmbedding.tapesAt_extra _ _ _ outside]
    simp only [priorityBackwardTapes,show p≠8 from (outside 8).symm,show p≠36 from (outside 36).symm,
      show p≠94 from (outside 94).symm,ite_false]

private noncomputable def priorityBackwardForwardRun {n : ℕ} (graph old requests : List (PriorityBackwardArc n))
    (suffix : PriorityBackwardWord) :
    let raw := steinerUnarySccConnectorGraphWord graph
    let H := encodeSteinerUnaryCutRowStream old
    let queue := encodeSteinerUnaryPriorityForwardRequests requests suffix
    let result := encodeSteinerUnaryCutRowStream (steinerUnaryPriorityForwardReplay graph old requests)
    PriorityBackwardRun (priorityBackwardCfg (some (.replay PriorityBackwardReplay.main)) {old := H,raw,queue})
      (priorityBackwardCfg (some (.graph true PriorityBackwardGraph.main)) {old := result,raw,queue := priorityBackwardDivider::suffix})
      (steinerUnaryPriorityForwardReplayClock.eval (raw.length+H.length+(encodeSteinerUnaryCutRowStream requests).length)) := by
  intro raw H queue result
  let first := steinerUnaryPriorityForwardReplayStart raw H queue
  let last := steinerUnaryPriorityForwardReplayHalted raw result (priorityBackwardDivider::suffix)
  let extra := priorityBackwardTapes {}
  let next := PriorityBackwardLabel.graph true PriorityBackwardGraph.main
  let mount := StackIndexEmbedding.mountedReturn priorityBackwardReplaySlots priorityBackwardReplayTag next extra
  have child := StackIndexEmbedding.mountedReturn_run priorityBackwardReplaySlots priorityBackwardReplayTag next extra
    (base := PriorityBackwardReplay.m) (host := priorityBackwardProgram) (fun _ => rfl)
    (steinerUnaryPriorityForwardReplayMachine_run graph old requests suffix)
  have entered : mount first = priorityBackwardCfg (some (.replay PriorityBackwardReplay.main)) {old := H,raw,queue} := by
    apply congrArg (fun tapes : PriorityBackwardTapes =>
      (⟨some (.replay PriorityBackwardReplay.main),priorityBackwardInitial,tapes⟩ : PriorityBackwardHost.Cfg))
    apply priorityBackwardReplayTapes {old := H,raw,queue} first.stk
    intro i
    fin_cases i <;> rfl
  have returned : mount last = priorityBackwardCfg (some next) {old := result,raw,queue := priorityBackwardDivider::suffix} := by
    apply congrArg (fun tapes : PriorityBackwardTapes => (⟨some next,priorityBackwardInitial,tapes⟩ : PriorityBackwardHost.Cfg))
    apply priorityBackwardReplayTapes {old := result,raw,queue := priorityBackwardDivider::suffix} last.stk
    intro i
    fin_cases i <;> rfl
  change PriorityBackwardRun (mount first) (mount last) _ at child
  rw [entered,returned] at child
  exact child

private theorem priorityBackwardRawLen {n : ℕ} (graph : List (PriorityBackwardArc n)) :
    (steinerUnarySccConnectorGraphWord graph).length=n+1+(encodeSteinerUnaryCutRowStream graph).length := by
  simp only [steinerUnarySccConnectorGraphWord,encodeSteinerUnaryGraphHopCodes,encodeSteinerUnaryGraphQueryFrame,
    encodeSteinerUnaryArcEnumerationInput,encodeSteinerUnaryCutRowStream,List.length_map,List.length_append,List.length_replicate,
    List.length_cons]
  omega

private theorem priorityBackwardRawLen_swap {n : ℕ} (graph : List (PriorityBackwardArc n)) :
    (steinerUnarySccConnectorGraphWord (graph.map Prod.swap)).length=(steinerUnarySccConnectorGraphWord graph).length := by
  simp only [steinerUnarySccConnectorGraphWord,List.length_map]
  rw [←steinerUnaryReverseGraphAnswer_fin]
  exact steinerUnaryReverseGraphAnswer_length (n,graph.map steinerUnaryArcValues)

private theorem priorityBackwardRowsLen_swap {n : ℕ} (rows : List (PriorityBackwardArc n)) :
    (encodeSteinerUnaryCutRowStream (rows.map Prod.swap)).length=(encodeSteinerUnaryCutRowStream rows).length := by
  have same := priorityBackwardRawLen_swap rows
  rw [priorityBackwardRawLen,priorityBackwardRawLen] at same
  omega

/-- A full graph word has one dimension field followed by its bare directed rows. -/
theorem steinerUnarySccConnectorGraphWord_length {n : ℕ} (graph : List (PriorityBackwardArc n)) :
    (steinerUnarySccConnectorGraphWord graph).length=n+1+(encodeSteinerUnaryCutRowStream graph).length :=
  priorityBackwardRawLen graph

/-- Transposing a full graph preserves the length of its unary word. -/
theorem steinerUnarySccConnectorGraphWord_swap_length {n : ℕ} (graph : List (PriorityBackwardArc n)) :
    (steinerUnarySccConnectorGraphWord (graph.map Prod.swap)).length=(steinerUnarySccConnectorGraphWord graph).length :=
  priorityBackwardRawLen_swap graph

/-- Swapping the two keys in every row preserves the length of the bare word. -/
theorem steinerUnaryCutRowStream_swap_length {n : ℕ} (rows : List (PriorityBackwardArc n)) :
    (encodeSteinerUnaryCutRowStream (rows.map Prod.swap)).length=(encodeSteinerUnaryCutRowStream rows).length :=
  priorityBackwardRowsLen_swap rows

private theorem priorityBackwardReplayRowsLength {n : ℕ} (graph old requests : List (PriorityBackwardArc n)) :
    (encodeSteinerUnaryCutRowStream (steinerUnaryPriorityForwardReplay graph old requests)).length≤
      (encodeSteinerUnaryCutRowStream old).length+2*n^2*requests.length := by
  induction requests generalizing old with
  | nil => exact Nat.le_refl _
  | cons d rest ih =>
    let H := steinerUnaryPriorityForwardUpdated graph old d.1 d.2
    have one := steinerUnaryPriorityForwardUpdated_length_le graph old d.1 d.2
    have later := ih H
    change (encodeSteinerUnaryCutRowStream (steinerUnaryPriorityForwardReplay graph H rest)).length ≤ _
    rw [List.length_cons,Nat.mul_succ]
    change (encodeSteinerUnaryCutRowStream H).length≤_ at one
    omega

private theorem priorityBackwardDemandCount {n : ℕ} (requests : List (PriorityBackwardArc n)) :
    requests.length≤(encodeSteinerUnaryCutRowStream requests).length := by
  unfold encodeSteinerUnaryCutRowStream
  simp only [List.length_map]
  induction requests with
  | nil => exact Nat.zero_le _
  | cons d rest ih =>
    rw [List.map_cons,show steinerUnaryArcValues d=(d.1.val,d.2.val) from rfl,encodeSteinerUnaryArcRows_cons]
    simp only [List.length_append,List.length_replicate,List.length_cons]
    omega

/-- Bound the backward stream by one native forward replay and the input and output transpositions. -/
noncomputable def steinerUnaryPriorityBackwardReplayClock : Polynomial ℕ :=
  let X : Polynomial ℕ := Polynomial.X
  steinerUnaryPriorityForwardReplayClock+Polynomial.C 6*X^3+Polynomial.C 7*X+Polynomial.C 31

/-- Native Algorithm 2 gives the ordered backward purchases with original edge directions. -/
noncomputable def steinerUnaryPriorityBackwardReplayMachine_run {n : ℕ} (graph old requests : List (PriorityBackwardArc n))
    (suffix : PriorityBackwardWord) :
    let raw := steinerUnarySccConnectorGraphWord graph
    let H := encodeSteinerUnaryCutRowStream old
    let queue := encodeSteinerUnaryPriorityForwardRequests requests suffix
    let result := encodeSteinerUnaryCutRowStream (steinerUnaryPriorityBackwardReplay graph old requests)
    let size := raw.length+H.length+(encodeSteinerUnaryCutRowStream requests).length
    PriorityBackwardRun (steinerUnaryPriorityBackwardReplayStart raw H queue)
      (steinerUnaryPriorityBackwardReplayHalted raw result (priorityBackwardDivider::suffix))
      (steinerUnaryPriorityBackwardReplayClock.eval size) := by
  intro raw H queue result size
  let G' := graph.map Prod.swap
  let H' := old.map Prod.swap
  let requests' := requests.map Prod.swap
  let reversedRaw := steinerUnarySccConnectorGraphWord G'
  let reversedH := encodeSteinerUnaryCutRowStream H'
  let rows := encodeSteinerUnaryCutRowStream requests
  let reversedRows := encodeSteinerUnaryCutRowStream requests'
  let lifted := steinerUnaryPriorityForwardReplay G' H' requests'
  let liftedRows := encodeSteinerUnaryCutRowStream lifted
  have graphRun := priorityBackwardFlipGraph graph {old := H,queue} false
  have history := priorityBackwardFlipRows old {raw := reversedRaw,queue} .old
  have extract := priorityBackwardExtract requests reversedRaw reversedH suffix
  have swap := priorityBackwardFlipRows requests {raw := reversedRaw,old := reversedH,queue := suffix} .requests
  have frame := priorityBackwardFrame requests' reversedRaw reversedH suffix
  have replay := priorityBackwardForwardRun G' H' requests' suffix
  have restore := priorityBackwardFlipGraph G' {old := liftedRows,queue := priorityBackwardDivider::suffix} true
  have invol : G'.map Prod.swap=graph := by simp [G',List.map_map,Function.comp_def]
  rw [invol] at restore
  have deliver := priorityBackwardFlipRows lifted {raw,queue := priorityBackwardDivider::suffix} .result
  have finish : PriorityBackwardRun (priorityBackwardCfg (some .finish) {old := result,raw,queue := priorityBackwardDivider::suffix})
      (steinerUnaryPriorityBackwardReplayHalted raw result (priorityBackwardDivider::suffix)) 1 := priorityBackwardOne rfl
  have prepared := priorityBackwardThen (priorityBackwardThen (priorityBackwardThen (priorityBackwardThen graphRun history) extract) swap) frame
  have searched := priorityBackwardThen (priorityBackwardThen prepared replay) restore
  have all := priorityBackwardThen (priorityBackwardThen searched deliver) finish
  have sameRaw : reversedRaw.length=raw.length := priorityBackwardRawLen_swap graph
  have sameH : reversedH.length=H.length := priorityBackwardRowsLen_swap old
  have sameRows : reversedRows.length=rows.length := priorityBackwardRowsLen_swap requests
  have expanded : liftedRows.length≤H.length+2*n^2*requests.length := by
    have fits := priorityBackwardReplayRowsLength G' H' requests'
    change liftedRows.length≤reversedH.length+2*n^2*requests'.length at fits
    simpa only [sameH,requests',List.length_map] using fits
  have rawSize : raw.length=n+1+(encodeSteinerUnaryCutRowStream graph).length := priorityBackwardRawLen graph
  have nFit : n≤size := by dsimp only [size]; omega
  have requestFit : requests.length≤size := by
    have count : requests.length≤rows.length := priorityBackwardDemandCount requests
    change requests.length≤raw.length+H.length+rows.length
    omega
  have cubic : 2*n^2*requests.length≤2*size^3 :=
    (Nat.mul_le_mul (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left nFit 2)) requestFit).trans_eq (by ring)
  refine ⟨all.toEvalsTo,all.steps_le_m.trans ?_⟩
  change 3*raw.length+2+steinerUnarySccSwapRowsClock.eval H.length+(2*rows.length+2)+steinerUnarySccSwapRowsClock.eval rows.length+
    (2*reversedRows.length+3)+steinerUnaryPriorityForwardReplayClock.eval (reversedRaw.length+reversedH.length+reversedRows.length)+
    (3*reversedRaw.length+2)+steinerUnarySccSwapRowsClock.eval liftedRows.length+1≤_
  simp only [sameRaw,sameH,sameRows,steinerUnaryPriorityBackwardReplayClock,steinerUnarySccSwapRowsClock,
    Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_X,Polynomial.eval_C]
  change _ ≤ steinerUnaryPriorityForwardReplayClock.eval (raw.length+H.length+rows.length)+6*size^3+7*size+31
  have width : size=raw.length+H.length+rows.length := rfl
  omega

end OnlineReachabilityPreservers
