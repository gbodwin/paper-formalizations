import OnlineReachabilityPreservers.SteinerUnarySccDemandReplayMachine
import OnlineReachabilityPreservers.SteinerUnarySccLiftBatchMachine
import OnlineReachabilityPreservers.SteinerUnarySccOriginalConnectorMachine

/-! Lift the chosen quotient purchases and add the original component connectors. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev SccPreserverArc (n : ℕ) := Fin n × Fin n
private abbrev SccPreserverSymbol := SteinerGraphSeedStartSymbol
private abbrev SccPreserverWord := List SccPreserverSymbol
private abbrev SccPreserverSelect := steinerUnarySccDemandReplayMachine
private abbrev SccPreserverLift := steinerUnarySccLiftBatchMachine
private abbrev SccPreserverConnect := steinerUnarySccOriginalConnectorMachine
private def sccPreserverDivider : SccPreserverSymbol := steinerGraphSeedEarlyDivider

/-- The connector rows are purchased at the first request, followed by the chosen crossing representatives. -/
noncomputable def steinerUnarySccPreserverRows {n : ℕ} (backward : Bool) (graph demands : List (SccPreserverArc n)) :
    List (SccPreserverArc n) :=
  match demands with
  | [] => []
  | _::_ => steinerSccConnectorRows graph.toFinset++steinerUnarySccLiftChoices
      (steinerUnarySccCondensationCrossings graph) (steinerUnarySccDemandReplayRows backward graph demands)

private theorem sccPreserverRowsNonempty {n : ℕ} (backward : Bool) (graph : List (SccPreserverArc n))
    (first : SccPreserverArc n) (rest : List (SccPreserverArc n)) :
    let G := graph.toFinset
    let selected := steinerUnarySccDemandReplayRows backward graph (first::rest)
    (steinerUnarySccPreserverRows backward graph (first::rest)).toFinset=connectors G∪liftedArcs G selected.toFinset := by
  intro G selected
  have sub := (steinerUnarySccDemandReplayRows_spec backward graph (first::rest)).2.1
  have lifts := steinerUnarySccLiftChoices_graph graph selected (fun d present =>
    (edge_condensation.mp (sub (List.mem_toFinset.mpr present))).1)
  change (steinerSccConnectorRows G++steinerUnarySccLiftChoices _ selected).toFinset=_
  rw [List.toFinset_append,(steinerSccConnectorRows_exact G).1,lifts]

/-- Both orientations use the same original-direction representatives when lifting their quotient edges. -/
theorem steinerUnarySccPreserverRows_toFinset {n : ℕ} (backward : Bool) (graph demands : List (SccPreserverArc n)) :
    (steinerUnarySccPreserverRows backward graph demands).toFinset=
      liftedRun (if backward then backwardRun else forwardRun) graph.toFinset demands := by
  cases demands with
  | nil => rfl
  | cons first rest =>
    rw [sccPreserverRowsNonempty]
    change connectors graph.toFinset∪liftedArcs graph.toFinset (steinerUnarySccDemandReplayRows backward graph (first::rest)).toFinset=_
    rw [steinerUnarySccDemandReplayRows_toFinset,steinerUnarySccProjectedDemandRows_eq]
    rfl

/-- Extending the revealed prefix can only add edges to the returned original graph. -/
theorem steinerUnarySccPreserverRows_prefix {n : ℕ} (backward : Bool) (graph : List (SccPreserverArc n))
    {earlier extended : List (SccPreserverArc n)} (part : earlier <+: extended) :
    (steinerUnarySccPreserverRows backward graph earlier).toFinset⊆(steinerUnarySccPreserverRows backward graph extended).toFinset := by
  rw [steinerUnarySccPreserverRows_toFinset,steinerUnarySccPreserverRows_toFinset]
  cases backward
  · exact liftedRun_prefix forwardRun (fun K _ => forwardRun_prefix K) graph.toFinset part
  · exact liftedRun_prefix backwardRun (fun K _ => backwardRun_prefix K) graph.toFinset part

/-- The returned original edges preserve every request and add at most two edges per original vertex to the quotient budget. -/
theorem steinerUnarySccPreserverRows_spec {n : ℕ} (backward : Bool) (graph demands : List (SccPreserverArc n)) :
    let H := (steinerUnarySccPreserverRows backward graph demands).toFinset
    let Q := (steinerUnarySccDemandReplayRows backward graph demands).toFinset
    H⊆graph.toFinset ∧ Preserves graph.toFinset H demands ∧ H.card≤Q.card+2*n := by
  cases demands with
  | nil => simp [steinerUnarySccPreserverRows,Preserves]
  | cons first rest =>
    let G := graph.toFinset
    let demands := first::rest
    let selected := steinerUnarySccDemandReplayRows backward graph demands
    let Q := selected.toFinset
    have q := steinerUnarySccDemandReplayRows_spec backward graph demands
    have sub : Q⊆condensation G := q.2.1
    have shape : (steinerUnarySccPreserverRows backward graph demands).toFinset=connectors G∪liftedArcs G Q :=
      sccPreserverRowsNonempty backward graph first rest
    change (steinerUnarySccPreserverRows backward graph demands).toFinset⊆G ∧
      Preserves G (steinerUnarySccPreserverRows backward graph demands).toFinset demands ∧
      (steinerUnarySccPreserverRows backward graph demands).toFinset.card≤Q.card+2*n
    rw [shape]
    have inside := Finset.union_subset (connectors_subset G) (liftedArcs_subset G Q)
    refine ⟨inside,?_,?_⟩
    · intro request member
      refine ⟨reach_mono inside,fun path => ?_⟩
      have projected : projectDemand G request∈steinerUnarySccProjectedDemandRows graph demands := by
        rw [steinerUnarySccProjectedDemandRows_eq]
        exact List.mem_map.mpr ⟨request,member,rfl⟩
      have reachable := (q.2.2 (projectDemand G request) projected).mpr (project_reach path)
      exact lift_selected_reach sub reachable request.1 request.2 rfl rfl
    · have connectorsBound : (connectors G).card≤2*n := by simpa only [Fintype.card_fin] using connectors_card G
      have liftsBound := liftedArcs_card G Q
      calc
        _ ≤ (connectors G).card+(liftedArcs G Q).card := Finset.card_union_le _ _
        _ ≤ 2*n+Q.card := Nat.add_le_add connectorsBound liftsBound
        _ = _ := Nat.add_comm _ _

private theorem sccPreserverSelectedCount {n : ℕ} (backward : Bool) (graph demands : List (SccPreserverArc n)) :
    (steinerUnarySccDemandReplayRows backward graph demands).length≤n^2 := by
  let keys := steinerUnarySccDemandReplayRows backward graph demands
  have unique : keys.Nodup := (steinerUnarySccDemandReplayRows_spec backward graph demands).1
  change keys.length≤_
  rw [← List.toFinset_card_of_nodup unique]
  simpa only [Fintype.card_prod,Fintype.card_fin,pow_two] using Finset.card_le_univ keys.toFinset

/-- The output has at most one lifted row per quotient edge and two connector rows per vertex. -/
theorem steinerUnarySccPreserverRows_encoded_length_le {n : ℕ} (backward : Bool)
    (graph demands : List (SccPreserverArc n)) :
    (encodeSteinerUnaryCutRowStream (steinerUnarySccPreserverRows backward graph demands)).length≤2*n*(2*n+n^2) := by
  refine (steinerUnaryCutRowStream_length_le _).trans (Nat.mul_le_mul_left _ ?_)
  cases demands with
  | nil => exact Nat.zero_le _
  | cons first rest =>
    let keys := steinerUnarySccDemandReplayRows backward graph (first::rest)
    let crossings := steinerUnarySccCondensationCrossings graph
    have lengthKeys (pending : List (SccPreserverArc n)) :
        (steinerUnarySccLiftChoices crossings pending).length≤pending.length := by
      induction pending with
      | nil => exact Nat.zero_le _
      | cons key later ih =>
        simp only [steinerUnarySccLiftChoices,List.flatMap_cons,List.length_append,List.length_cons] at ih ⊢
        have single : (steinerUnarySccLiftRepresentative key crossings).toList.length≤1 := by
          cases steinerUnarySccLiftRepresentative key crossings <;> simp
        omega
    change (steinerSccConnectorRows graph.toFinset++steinerUnarySccLiftChoices crossings keys).length≤_
    rw [List.length_append]
    exact Nat.add_le_add (steinerSccConnectorRows_exact graph.toFinset).2
      ((lengthKeys keys).trans (sccPreserverSelectedCount backward graph (first::rest)))

private instance : DecidableEq SccPreserverSymbol :=
  inferInstanceAs (DecidableEq (Unit ⊕ (Bool ⊕ (Bool ⊕ Option Bool))))
private instance : Fintype SccPreserverSymbol := SccPreserverSelect.Γk₀Fin
private instance : Fintype SccPreserverSelect.Λ := SccPreserverSelect.ΛFin
private instance : Fintype SccPreserverSelect.σ := SccPreserverSelect.σFin
private instance : Fintype SccPreserverLift.Λ := SccPreserverLift.ΛFin
private instance : Fintype SccPreserverLift.σ := SccPreserverLift.σFin
private instance : Fintype SccPreserverConnect.Λ := SccPreserverConnect.ΛFin
private instance : Fintype SccPreserverConnect.σ := SccPreserverConnect.σFin

private inductive SccPreserverTransfer where
  | separateTable | tableBody | queries | collect | deliver
  deriving DecidableEq
private instance : Fintype SccPreserverTransfer where
  elems := {.separateTable,.tableBody,.queries,.collect,.deliver}
  complete stage := by cases stage <;> decide

private inductive SccPreserverLabel where
  | select (backward : Bool) (state : SccPreserverSelect.Λ)
  | transfer (stage : SccPreserverTransfer)
  | peek | copy | restore | mark
  | liftEdges (state : SccPreserverLift.Λ)
  | connectors (state : SccPreserverConnect.Λ)
  | finish
  deriving Fintype

private abbrev SccPreserverRegister := Option SccPreserverSymbol × SccPreserverSelect.σ × SccPreserverLift.σ × SccPreserverConnect.σ
private abbrev SccPreserverCode := StackMachineTag.Program (Fin 173) SccPreserverSymbol SccPreserverLabel SccPreserverRegister
private def sccPreserverInitial : SccPreserverRegister :=
  (none,SccPreserverSelect.initialState,SccPreserverLift.initialState,SccPreserverConnect.initialState)
private def sccPreserverRecord (seen : Option SccPreserverSymbol) : SccPreserverRegister := (seen,sccPreserverInitial.2)
private def sccPreserverConnectEntry : SccPreserverConnect.Λ :=
  (steinerUnarySccOriginalConnectorTableStart [] [] []).l.getD SccPreserverConnect.main
private def sccPreserverSelectEntry (backward : Bool) : SccPreserverSelect.Λ :=
  (steinerUnarySccDemandReplayStart backward [] []).l.getD SccPreserverSelect.main

private def sccPreserverTransferSource : SccPreserverTransfer → Fin 173
  | .separateTable => 52
  | .collect => 42
  | _ => 171
private def sccPreserverTransferDestination : SccPreserverTransfer → Fin 173
  | .separateTable | .collect => 171
  | .tableBody => 45
  | .queries => 63
  | .deliver => 70
private def sccPreserverTransferAfter : SccPreserverTransfer → SccPreserverLabel
  | .separateTable => .transfer .tableBody
  | .tableBody => .peek
  | .queries => .liftEdges SccPreserverLift.main
  | .collect => .transfer .deliver
  | .deliver => .finish
private def sccPreserverMove (stage : SccPreserverTransfer) :
    StackPrefixMove (Fin 173) SccPreserverSymbol SccPreserverLabel SccPreserverRegister where
  source := sccPreserverTransferSource stage
  destination := sccPreserverTransferDestination stage
  apart := by cases stage <;> decide
  delimiter := if stage=.separateTable then some sccPreserverDivider else none
  insert := []
  again := .transfer stage
  after := some (sccPreserverTransferAfter stage)
  initial := sccPreserverInitial
  record := sccPreserverRecord
  read := Prod.fst
  read_record _ := rfl

private def sccPreserverCopy : StackWordCopy (Fin 173) SccPreserverSymbol SccPreserverLabel SccPreserverRegister where
  source := 69
  scratch := 170
  destination := 171
  source_scratch := by decide
  source_destination := by decide
  scratch_destination := by decide
  scan := .copy
  restore := .restore
  after := some .mark
  initial := sccPreserverInitial
  record := sccPreserverRecord
  read := Prod.fst
  read_record _ := rfl

private def sccPreserverSelectSlots : Fin 170 ↪ Fin 173 where
  toFun p := ⟨p.val,p.isLt.trans (by decide)⟩
  inj' := fun _ _ eq => Fin.ext (congrArg (Fin.val : Fin 173 → ℕ) eq)

private def sccPreserverLiftPorts (p : Fin 20) : Fin 173 :=
  ![0,1,172,3,4,5,6,171,8,9,10,11,12,13,14,15,70,2,63,19] p
private def sccPreserverLiftSlots : Fin 20 ↪ Fin 173 where
  toFun := sccPreserverLiftPorts
  inj' := by
    change ∀ a b : Fin 20, sccPreserverLiftPorts a=sccPreserverLiftPorts b → a=b
    decide

private def sccPreserverConnectPortNumber (p : Fin 58) : ℕ :=
  if p.val=2 then 171 else if p.val=7 then 172 else p.val
private def sccPreserverConnectPorts (p : Fin 58) : Fin 173 :=
  ⟨sccPreserverConnectPortNumber p,by
    unfold sccPreserverConnectPortNumber
    have range := p.isLt
    split <;> (try split) <;> omega⟩
private def sccPreserverConnectSlots : Fin 58 ↪ Fin 173 where
  toFun := sccPreserverConnectPorts
  inj' := by
    intro a b same
    apply Fin.ext
    have aFits := a.isLt
    have bFits := b.isLt
    have values : sccPreserverConnectPortNumber a=sccPreserverConnectPortNumber b := congrArg Fin.val same
    unfold sccPreserverConnectPortNumber at values
    repeat (first | omega | split at values)

private def sccPreserverSelectTag (backward : Bool) : StackMachineTag SccPreserverSymbol SccPreserverSymbol
    SccPreserverSelect.Λ SccPreserverLabel SccPreserverSelect.σ SccPreserverRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister s := (none,s,SccPreserverLift.initialState,SccPreserverConnect.initialState)
  readRegister := fun s => s.2.1
  writeLabel := .select backward
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def sccPreserverLiftTag : StackMachineTag SccPreserverSymbol SccPreserverSymbol
    SccPreserverLift.Λ SccPreserverLabel SccPreserverLift.σ SccPreserverRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister s := (none,SccPreserverSelect.initialState,s,SccPreserverConnect.initialState)
  readRegister := fun s => s.2.2.1
  writeLabel := .liftEdges
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def sccPreserverConnectTag : StackMachineTag SccPreserverSymbol SccPreserverSymbol
    SccPreserverConnect.Λ SccPreserverLabel SccPreserverConnect.σ SccPreserverRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister s := (none,SccPreserverSelect.initialState,SccPreserverLift.initialState,s)
  readRegister := fun s => s.2.2.2
  writeLabel := .connectors
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def sccPreserverProgram : SccPreserverLabel → SccPreserverCode
  | .select backward state => StackIndexEmbedding.statement sccPreserverSelectSlots <|
      (sccPreserverSelectTag backward).returningStatement (.transfer .separateTable) (SccPreserverSelect.m state)
  | .transfer stage => (sccPreserverMove stage).code
  | .peek => peek 68 (fun _ seen => sccPreserverRecord seen) <|
      branch (fun r => r.1.isSome)
        (load (fun _ => sccPreserverInitial) (goto fun _ => .copy))
        (load (fun _ => sccPreserverInitial) halt)
  | .copy => sccPreserverCopy.scanCode
  | .restore => sccPreserverCopy.restorePart.code
  | .mark => push 63 (fun _ => sccPreserverDivider) (goto fun _ => .transfer .queries)
  | .liftEdges state => StackIndexEmbedding.statement sccPreserverLiftSlots <|
      sccPreserverLiftTag.returningStatement (.connectors sccPreserverConnectEntry) (SccPreserverLift.m state)
  | .connectors state => StackIndexEmbedding.statement sccPreserverConnectSlots <|
      sccPreserverConnectTag.returningStatement (.transfer .collect) (SccPreserverConnect.m state)
  | .finish => halt

/-- Compute the actual original-graph preserver in either orientation. -/
abbrev steinerUnarySccPreserverMachine : FinTM2 where
  K := Fin 173
  k₀ := 52
  k₁ := 70
  Γ _ := SccPreserverSymbol
  Λ := SccPreserverLabel
  σ := SccPreserverRegister
  main := .select false SccPreserverSelect.main
  initialState := sccPreserverInitial
  m := sccPreserverProgram

private abbrev SccPreserverHost := steinerUnarySccPreserverMachine
private abbrev SccPreserverTapes := Fin 173 → SccPreserverWord
private structure SccPreserverFields where
  crossings : SccPreserverWord := []
  forward : SccPreserverWord := []
  quotient : SccPreserverWord := []
  backward : SccPreserverWord := []
  connectors : SccPreserverWord := []
  labels : SccPreserverWord := []
  table : SccPreserverWord := []
  original : SccPreserverWord := []
  queue : SccPreserverWord := []
  raw : SccPreserverWord := []
  bare : SccPreserverWord := []
  records : SccPreserverWord := []
  selected : SccPreserverWord := []
  output : SccPreserverWord := []
  reversed : SccPreserverWord := []

private def sccPreserverTapes (f : SccPreserverFields) : SccPreserverTapes := fun p =>
  if p=2 then f.crossings else if p=3 then f.forward else if p=7 then f.quotient else if p=40 then f.backward
  else if p=42 then f.connectors else if p=45 then f.labels else if p=52 then f.table else if p=53 then f.original
  else if p=63 then f.queue else if p=64 then f.raw else if p=65 then f.bare else if p=68 then f.records
  else if p=69 then f.selected else if p=70 then f.output else if p=171 then f.reversed else []
private def sccPreserverCfg (label : Option SccPreserverLabel) (f : SccPreserverFields) : SccPreserverHost.Cfg :=
  ⟨label,sccPreserverInitial,sccPreserverTapes f⟩
private abbrev SccPreserverRun (first last : SccPreserverHost.Cfg) (ticks : ℕ) :=
  EvalsToInTime SccPreserverHost.step first (some last) ticks

/-- Start with the original graph and the revealed demands. -/
def steinerUnarySccPreserverStart (backward : Bool) (original demands : SccPreserverWord) : SccPreserverHost.Cfg :=
  sccPreserverCfg (some (.select backward (sccPreserverSelectEntry backward))) {table := original,queue := demands}

/-- The original graph word and bare demands can be wired directly into the worker. -/
theorem steinerUnarySccPreserverStart_stk (backward : Bool) (original demands : SccPreserverWord) :
    (steinerUnarySccPreserverStart backward original demands).stk=
      fun i => if i=52 then original else if i=63 then demands else [] := by
  funext i
  fin_cases i <;> rfl

/-- Return the original purchased edges on tape seventy, along with the graph and selection archives. -/
def steinerUnarySccPreserverHalted (crossings forward quotient backward labels suffix original raw bare records selected output : SccPreserverWord) :
    SccPreserverHost.Cfg :=
  sccPreserverCfg none {crossings,forward,quotient,backward,labels,table := suffix,original,raw,bare,records,selected,output}

private def sccPreserverOne {first last : SccPreserverHost.Cfg} (step : SccPreserverHost.step first=some last) :
    SccPreserverRun first last 1 := ⟨⟨1,step⟩,le_rfl⟩
private def sccPreserverThen {first middle last : SccPreserverHost.Cfg} {x y : ℕ}
    (before : SccPreserverRun first middle x) (after : SccPreserverRun middle last y) :
    SccPreserverRun first last (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ before after

private def sccPreserverSetField (port : Fin 173) (f : SccPreserverFields) (word : SccPreserverWord) : SccPreserverFields :=
  if port=42 then {f with connectors := word} else if port=45 then {f with labels := word}
  else if port=52 then {f with table := word} else if port=63 then {f with queue := word}
  else if port=70 then {f with output := word}
  else {f with reversed := word}

private theorem sccPreserverSetTapes {port : Fin 173} (f : SccPreserverFields) (word : SccPreserverWord)
    (editable : port=42 ∨ port=45 ∨ port=52 ∨ port=63 ∨ port=70 ∨ port=171) :
    Function.update (sccPreserverTapes f) port word=sccPreserverTapes (sccPreserverSetField port f word) := by
  funext p
  by_cases same : p=port
  · subst p
    rcases editable with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
  · rw [Function.update_of_ne same]
    rcases editable with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [sccPreserverTapes,sccPreserverSetField,same]

private theorem sccPreserverSelectTapes (f : SccPreserverFields) (t : Fin 170 → SccPreserverWord)
    (mounted : ∀ i, t i=sccPreserverTapes f (sccPreserverSelectSlots i)) :
    StackIndexEmbedding.tapesAt sccPreserverSelectSlots (fun i => (t i).map id)
      (sccPreserverTapes {reversed := f.reversed})=sccPreserverTapes f := by
  apply StackIndexEmbedding.tapesAt_map_id _ _ _ _ mounted
  intro p outside
  simp only [sccPreserverTapes,show p≠2 from (outside 2).symm,show p≠3 from (outside 3).symm,
    show p≠7 from (outside 7).symm,show p≠40 from (outside 40).symm,show p≠42 from (outside 42).symm,
    show p≠45 from (outside 45).symm,show p≠52 from (outside 52).symm,show p≠53 from (outside 53).symm,
    show p≠63 from (outside 63).symm,show p≠64 from (outside 64).symm,show p≠65 from (outside 65).symm,
    show p≠68 from (outside 68).symm,show p≠69 from (outside 69).symm,show p≠70 from (outside 70).symm,ite_false]

private noncomputable def sccPreserverSelectedFields {n : ℕ} (backward : Bool) (graph demands : List (SccPreserverArc n))
    (suffix : SccPreserverWord) : SccPreserverFields :=
  let quotient := steinerUnarySccCondensationRows graph
  {crossings := (steinerUnarySccGraphCrossingAnswer graph).reverse
   quotient := encodeSteinerUnaryCutRowStream quotient
   table := steinerUnarySccLabelTableAnswer graph++sccPreserverDivider::suffix
   original := (steinerUnaryOriginalLateGraph graph).reverse
   raw := steinerUnarySccConnectorGraphWord quotient
   bare := encodeSteinerUnaryCutRowStream graph
   records := (steinerUnarySccProjectionStreamAnswer graph demands).reverse
   selected := encodeSteinerUnaryCutRowStream (steinerUnarySccDemandReplayRows backward graph demands)}

private noncomputable def sccPreserverSelectRun {n : ℕ} (backward : Bool) (graph demands : List (SccPreserverArc n))
    (suffix : SccPreserverWord) :
    let input := encodeSteinerUnarySccCondensation graph suffix
    let pairs := encodeSteinerUnaryCutRowStream demands
    SccPreserverRun (steinerUnarySccPreserverStart backward input pairs)
      (sccPreserverCfg (some (.transfer .separateTable)) (sccPreserverSelectedFields backward graph demands suffix))
      (steinerUnarySccDemandReplayClock.eval ((encodeSteinerUnarySccCondensation graph []).length+pairs.length)) := by
  intro input pairs
  let f := sccPreserverSelectedFields backward graph demands suffix
  let first := steinerUnarySccDemandReplayStart backward input pairs
  let last := steinerUnarySccDemandReplayHalted f.crossings f.quotient f.table f.original f.raw f.bare f.records f.selected
  let extra := sccPreserverTapes {}
  let resume := SccPreserverLabel.transfer .separateTable
  let tag := sccPreserverSelectTag backward
  let mount := StackIndexEmbedding.mountedReturn sccPreserverSelectSlots tag resume extra
  have child := StackIndexEmbedding.mountedReturn_run sccPreserverSelectSlots tag resume extra
    (base := SccPreserverSelect.m) (host := sccPreserverProgram) (fun _ => rfl) (steinerUnarySccDemandReplayMachine_run backward graph demands suffix)
  have entered : mount first = steinerUnarySccPreserverStart backward input pairs := by
    apply congrArg (fun t : SccPreserverTapes =>
      (⟨some (.select backward (sccPreserverSelectEntry backward)),sccPreserverInitial,t⟩ : SccPreserverHost.Cfg))
    apply sccPreserverSelectTapes {table := input,queue := pairs} first.stk
    intro i
    fin_cases i <;> rfl
  have returned : mount last = sccPreserverCfg (some resume) f := by
    apply congrArg (fun t : SccPreserverTapes => (⟨some resume,sccPreserverInitial,t⟩ : SccPreserverHost.Cfg))
    apply sccPreserverSelectTapes f last.stk
    intro i
    fin_cases i <;> rfl
  change SccPreserverRun (mount first) (mount last) _ at child
  rw [entered,returned] at child
  exact child

private noncomputable def sccPreserverSeparate {n : ℕ} (backward : Bool) (graph demands : List (SccPreserverArc n))
    (suffix : SccPreserverWord) :
    let f := sccPreserverSelectedFields backward graph demands suffix
    let labels := steinerUnarySccLabelTableAnswer graph
    SccPreserverRun (sccPreserverCfg (some (.transfer .separateTable)) f)
      (sccPreserverCfg (some .peek) {f with table := suffix,labels}) (2*labels.length+2) := by
  intro f labels
  let split : SccPreserverFields := {f with table := suffix,reversed := labels.reverse}
  have accepted : ∀ symbol ∈ labels, (sccPreserverMove .separateTable).accept (some symbol)=true := by
    intro symbol member
    change symbol ∈ (encodeSteinerUnaryArcRows
      (((List.finRange n).map (fun v => (v,componentLabel graph.toFinset v))).map steinerUnaryArcValues)).map
      steinerGraphSeedWordSymbol at member
    obtain ⟨tag,_,rfl⟩ := List.mem_map.mp member
    cases tag <;> rfl
  have capture := (sccPreserverMove .separateTable).run (host := sccPreserverProgram) rfl labels
    (sccPreserverDivider::suffix) (sccPreserverTapes f) rfl accepted rfl
  change SccPreserverRun (sccPreserverCfg (some (.transfer .separateTable)) f)
    ⟨some (.transfer .tableBody),sccPreserverInitial,Function.update
      (Function.update (sccPreserverTapes f) 171 ([]++labels.reverse++[])) 52 suffix⟩ (labels.length+1) at capture
  simp only [List.nil_append,List.append_nil,sccPreserverSetTapes (port := 171) (editable := by decide),
    sccPreserverSetTapes (port := 52) (editable := by decide)] at capture
  have restore := (sccPreserverMove .tableBody).runAll (host := sccPreserverProgram) rfl
    labels.reverse (sccPreserverTapes split) rfl rfl
  change SccPreserverRun (sccPreserverCfg (some (.transfer .tableBody)) split)
    ⟨some .peek,sccPreserverInitial,Function.update
      (Function.update (sccPreserverTapes split) 45 ([]++labels.reverse.reverse++[])) 171 []⟩
    (labels.reverse.length+1) at restore
  simp only [List.nil_append,List.append_nil,List.reverse_reverse,List.length_reverse,
    sccPreserverSetTapes (port := 45) (editable := by decide),sccPreserverSetTapes (port := 171) (editable := by decide)] at restore
  have all := sccPreserverThen capture restore
  exact ⟨all.toEvalsTo,all.steps_le_m.trans (by omega)⟩

private def sccPreserverPeekEmpty (f : SccPreserverFields) (empty : f.records=[]) :
    SccPreserverRun (sccPreserverCfg (some .peek) f) (sccPreserverCfg none f) 1 := by
  apply sccPreserverOne
  change some (cond f.records.head?.isSome (sccPreserverCfg (some .copy) f) (sccPreserverCfg none f))=_
  rw [empty]
  rfl

private def sccPreserverPeekReady (f : SccPreserverFields) (present : f.records≠[]) :
    SccPreserverRun (sccPreserverCfg (some .peek) f) (sccPreserverCfg (some .copy) f) 1 := by
  apply sccPreserverOne
  cases seen : f.records with
  | nil => exact (present seen).elim
  | cons head rest =>
    change some (cond f.records.head?.isSome (sccPreserverCfg (some .copy) f) (sccPreserverCfg none f))=_
    rw [seen]
    rfl

private def sccPreserverPrepareQueries (f : SccPreserverFields) (queueClear : f.queue=[])
    (scratchClear : f.reversed=[]) :
    SccPreserverRun (sccPreserverCfg (some .copy) f)
      (sccPreserverCfg (some (.liftEdges SccPreserverLift.main)) {f with queue := f.selected++[sccPreserverDivider],reversed := []})
      (3*f.selected.length+4) := by
  let copiedFields : SccPreserverFields := {f with reversed := f.selected.reverse}
  let marked : SccPreserverFields := {copiedFields with queue := [sccPreserverDivider]}
  have copied := sccPreserverCopy.run (host := sccPreserverProgram) rfl rfl f.selected
    (sccPreserverTapes f) rfl rfl
  change SccPreserverRun (sccPreserverCfg (some .copy) f)
    ⟨some .mark,sccPreserverInitial,Function.update (sccPreserverTapes f) 171 (f.selected.reverse++f.reversed)⟩
    (2*f.selected.length+2) at copied
  have copyRun : SccPreserverRun (sccPreserverCfg (some .copy) f) (sccPreserverCfg (some .mark) copiedFields)
      (2*f.selected.length+2) := by
    rw [scratchClear,List.append_nil,sccPreserverSetTapes (editable := by decide)] at copied
    exact copied
  have markRun : SccPreserverRun (sccPreserverCfg (some .mark) copiedFields)
      (sccPreserverCfg (some (.transfer .queries)) marked) 1 := by
    apply sccPreserverOne
    change some (⟨some (.transfer .queries),sccPreserverInitial,Function.update
      (sccPreserverTapes copiedFields) 63 (sccPreserverDivider::f.queue)⟩ : SccPreserverHost.Cfg)=_
    rw [queueClear,sccPreserverSetTapes (editable := by decide)]
    rfl
  have transfer := (sccPreserverMove .queries).runAll (host := sccPreserverProgram) rfl
    f.selected.reverse (sccPreserverTapes marked) rfl rfl
  change SccPreserverRun (sccPreserverCfg (some (.transfer .queries)) marked)
    ⟨some (.liftEdges SccPreserverLift.main),sccPreserverInitial,Function.update
      (Function.update (sccPreserverTapes marked) 63 ([]++f.selected.reverse.reverse++[sccPreserverDivider])) 171 []⟩
    (f.selected.reverse.length+1) at transfer
  simp only [List.nil_append,List.reverse_reverse,List.length_reverse,
    sccPreserverSetTapes (port := 63) (editable := by decide),sccPreserverSetTapes (port := 171) (editable := by decide)] at transfer
  have total := sccPreserverThen (sccPreserverThen copyRun markRun) transfer
  exact ⟨total.toEvalsTo,total.steps_le_m.trans (by omega)⟩

private theorem sccPreserverLiftTapes (f : SccPreserverFields) (t : Fin 20 → SccPreserverWord)
    (mounted : ∀ i, t i=sccPreserverTapes f (sccPreserverLiftSlots i)) :
    StackIndexEmbedding.tapesAt sccPreserverLiftSlots (fun i => (t i).map id)
      (sccPreserverTapes {f with crossings := [],queue := [],output := [],reversed := []})=sccPreserverTapes f := by
  apply StackIndexEmbedding.tapesAt_map_id _ _ _ _ mounted
  intro p outside
  simp only [sccPreserverTapes,show p≠2 from (outside 17).symm,show p≠63 from (outside 18).symm,
    show p≠70 from (outside 16).symm,show p≠171 from (outside 7).symm,ite_false]

private noncomputable def sccPreserverSeparatedFields {n : ℕ} (backward : Bool)
    (graph demands : List (SccPreserverArc n)) (suffix : SccPreserverWord) : SccPreserverFields :=
  {sccPreserverSelectedFields backward graph demands suffix with table := suffix,labels := steinerUnarySccLabelTableAnswer graph}

private noncomputable def sccPreserverRunLift {n : ℕ} (backward : Bool) (graph demands : List (SccPreserverArc n))
    (suffix : SccPreserverWord) :
    let records := steinerUnarySccCondensationCrossings graph
    let keys := steinerUnarySccDemandReplayRows backward graph demands
    let f := sccPreserverSeparatedFields backward graph demands suffix
    let output := encodeSteinerUnaryCutRowStream (steinerUnarySccLiftChoices records keys)
    SccPreserverRun (sccPreserverCfg (some (.liftEdges SccPreserverLift.main)) {f with queue := f.selected++[sccPreserverDivider]})
      (sccPreserverCfg (some (.connectors sccPreserverConnectEntry)) {f with output})
      (steinerUnarySccLiftBatchClock.eval (f.crossings.length+f.selected.length)) := by
  intro records keys f output
  let first := steinerUnarySccLiftBatchStart f.crossings (f.selected++[sccPreserverDivider])
  let last := steinerUnarySccLiftBatchHalted f.crossings [] output
  let extra := sccPreserverTapes {f with crossings := [],queue := [],output := [],reversed := []}
  let resume := SccPreserverLabel.connectors sccPreserverConnectEntry
  let mount := StackIndexEmbedding.mountedReturn sccPreserverLiftSlots sccPreserverLiftTag resume extra
  have child := StackIndexEmbedding.mountedReturn_run sccPreserverLiftSlots sccPreserverLiftTag resume extra
    (base := SccPreserverLift.m) (host := sccPreserverProgram) (fun _ => rfl)
    (steinerUnarySccLiftBatchMachine_run records keys [])
  have entered : mount first=sccPreserverCfg (some (.liftEdges SccPreserverLift.main)) {f with queue := f.selected++[sccPreserverDivider]} := by
    apply congrArg (fun t : SccPreserverTapes => (⟨some (.liftEdges SccPreserverLift.main),sccPreserverInitial,t⟩ : SccPreserverHost.Cfg))
    apply sccPreserverLiftTapes {f with queue := f.selected++[sccPreserverDivider]} first.stk
    intro i
    fin_cases i <;> rfl
  have returned : mount last=sccPreserverCfg (some resume) {f with output} := by
    apply congrArg (fun t : SccPreserverTapes => (⟨some resume,sccPreserverInitial,t⟩ : SccPreserverHost.Cfg))
    apply sccPreserverLiftTapes {f with output} last.stk
    intro i
    fin_cases i <;> rfl
  change SccPreserverRun (mount first) (mount last) (steinerUnarySccLiftBatchClock.eval (f.crossings.length+f.selected.length)) at child
  rw [entered,returned] at child
  exact child

private theorem sccPreserverConnectorTapes (f : SccPreserverFields) (t : Fin 58 → SccPreserverWord)
    (mounted : ∀ i, t i=sccPreserverTapes f (sccPreserverConnectSlots i)) :
    StackIndexEmbedding.tapesAt sccPreserverConnectSlots (fun i => (t i).map id)
      (sccPreserverTapes {f with forward := [],backward := [],connectors := []})=sccPreserverTapes f := by
  apply StackIndexEmbedding.tapesAt_map_id _ _ _ _ mounted
  intro p outside
  simp only [sccPreserverTapes,show p≠3 from (outside 3).symm,show p≠40 from (outside 40).symm,
    show p≠42 from (outside 42).symm,ite_false]

private noncomputable def sccPreserverConnectRun {n : ℕ} (backward : Bool) (graph demands : List (SccPreserverArc n))
    (suffix : SccPreserverWord) :
    let G := graph.toFinset
    let raw := steinerUnarySccConnectorGraphWord graph
    let output := encodeSteinerUnaryCutRowStream (steinerUnarySccLiftChoices
      (steinerUnarySccCondensationCrossings graph) (steinerUnarySccDemandReplayRows backward graph demands))
    let f := {sccPreserverSeparatedFields backward graph demands suffix with output}
    let forward := steinerUnarySccConnectorGraphWord (steinerPresentArcQueries G)
    let backwardGraph := steinerUnarySccConnectorGraphWord (steinerPresentArcQueries (reverseArcs G))
    let connectors := encodeSteinerUnaryCutRowStream (steinerSccConnectorRows G)
    SccPreserverRun (sccPreserverCfg (some (.connectors sccPreserverConnectEntry)) f)
      (sccPreserverCfg (some (.transfer .collect)) {f with forward,backward := backwardGraph,connectors})
      (2*raw.length+3*f.labels.length+steinerUnarySccConnectorGraphClock.eval (raw.length+f.labels.length)+7) := by
  intro G raw output f forward backwardGraph connectors
  let first := steinerUnarySccOriginalConnectorTableStart f.labels suffix f.original
  let last := steinerUnarySccOriginalConnectorHalted connectors forward backwardGraph f.labels suffix f.original
  let extra := sccPreserverTapes {f with forward := [],backward := [],connectors := []}
  let resume := SccPreserverLabel.transfer .collect
  let mount := StackIndexEmbedding.mountedReturn sccPreserverConnectSlots sccPreserverConnectTag resume extra
  have child := StackIndexEmbedding.mountedReturn_run sccPreserverConnectSlots sccPreserverConnectTag resume extra
    (base := SccPreserverConnect.m) (host := sccPreserverProgram) (fun _ => rfl)
    (steinerUnarySccOriginalConnectorMachine_run_from_table graph suffix)
  have entered : mount first=sccPreserverCfg (some (.connectors sccPreserverConnectEntry)) f := by
    apply congrArg (fun t : SccPreserverTapes => (⟨some (.connectors sccPreserverConnectEntry),sccPreserverInitial,t⟩ : SccPreserverHost.Cfg))
    apply sccPreserverConnectorTapes f first.stk
    intro i
    fin_cases i <;> rfl
  have returned : mount last=sccPreserverCfg (some resume) {f with forward,backward := backwardGraph,connectors} := by
    apply congrArg (fun t : SccPreserverTapes => (⟨some resume,sccPreserverInitial,t⟩ : SccPreserverHost.Cfg))
    apply sccPreserverConnectorTapes {f with forward,backward := backwardGraph,connectors} last.stk
    intro i
    fin_cases i <;> rfl
  change SccPreserverRun (mount first) (mount last) _ at child
  rw [entered,returned] at child
  exact child

private def sccPreserverAppendConnectors (f : SccPreserverFields) (scratchClear : f.reversed=[]) :
    SccPreserverRun (sccPreserverCfg (some (.transfer .collect)) f)
      (sccPreserverCfg none {f with connectors := [],output := f.connectors++f.output,reversed := []})
      (2*f.connectors.length+3) := by
  let collected : SccPreserverFields := {f with connectors := [],reversed := f.connectors.reverse}
  have collect := (sccPreserverMove .collect).runAll (host := sccPreserverProgram) rfl f.connectors (sccPreserverTapes f) rfl rfl
  change SccPreserverRun (sccPreserverCfg (some (.transfer .collect)) f)
    ⟨some (.transfer .deliver),sccPreserverInitial,Function.update
      (Function.update (sccPreserverTapes f) 171 ([]++f.connectors.reverse++f.reversed)) 42 []⟩ (f.connectors.length+1) at collect
  simp only [List.nil_append,scratchClear,List.append_nil,sccPreserverSetTapes (port := 171) (editable := by decide),
    sccPreserverSetTapes (port := 42) (editable := by decide)] at collect
  have deliver := (sccPreserverMove .deliver).runAll (host := sccPreserverProgram) rfl
    f.connectors.reverse (sccPreserverTapes collected) rfl rfl
  change SccPreserverRun (sccPreserverCfg (some (.transfer .deliver)) collected)
    ⟨some .finish,sccPreserverInitial,Function.update (Function.update
      (sccPreserverTapes collected) 70 ([]++f.connectors.reverse.reverse++f.output)) 171 []⟩
    (f.connectors.reverse.length+1) at deliver
  simp only [List.nil_append,List.reverse_reverse,List.length_reverse,sccPreserverSetTapes (port := 70) (editable := by decide),
    sccPreserverSetTapes (port := 171) (editable := by decide)] at deliver
  have halt : SccPreserverRun (sccPreserverCfg (some .finish)
      {f with connectors := [],output := f.connectors++f.output,reversed := []})
      (sccPreserverCfg none {f with connectors := [],output := f.connectors++f.output,reversed := []}) 1 := sccPreserverOne rfl
  have combined := sccPreserverThen (sccPreserverThen collect deliver) halt
  exact ⟨combined.toEvalsTo,combined.steps_le_m.trans (by omega)⟩

private theorem sccPreserverRecordNonempty {n : ℕ} (graph : List (SccPreserverArc n))
    (request : SccPreserverArc n) (later : List (SccPreserverArc n)) :
    (steinerUnarySccProjectionStreamAnswer graph (request::later)).reverse≠[] := by
  intro empty
  have missing := congrArg List.reverse empty
  simp only [List.reverse_reverse,List.reverse_nil,steinerUnarySccProjectionStreamAnswer,
    steinerUnarySccProjectionRecords,encodeSteinerUnarySccProjectionRecords,List.map_cons,List.flatMap_cons,
    List.append_eq_nil_iff] at missing
  have word := missing.1.1
  simp only [encodeSteinerUnaryCutRowStream,List.map_cons,show steinerUnaryArcValues request=(request.1.val,request.2.val) from rfl,
    encodeSteinerUnaryArcRows_cons,List.map_append,List.map_replicate,List.append_eq_nil_iff] at word
  exact (List.cons_ne_nil _ _) word.2

private theorem sccPreserverClockMono (p : Polynomial ℕ) : Monotone p.eval := by
  intro x y fits
  change p.eval x≤p.eval y
  rw [Polynomial.eval_eq_sum_range,Polynomial.eval_eq_sum_range]
  exact Finset.sum_le_sum fun _ _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left fits _)

private noncomputable def sccPreserverLiftAndConnectClock : Polynomial ℕ :=
  let X : Polynomial ℕ := Polynomial.X
  steinerUnarySccLiftBatchClock.comp (Polynomial.C 2*X^3+Polynomial.C 2*X^2+X)+
    steinerUnarySccConnectorGraphClock.comp (X+Polynomial.C 2*X^2)+
    Polynomial.C 6*X^3+Polynomial.C 18*X^2+Polynomial.C 2*X+Polynomial.C 20

/-- Bound both orientations from the original graph and the revealed demand stream. -/
noncomputable def steinerUnarySccPreserverClock : Polynomial ℕ :=
  steinerUnarySccDemandReplayClock+sccPreserverLiftAndConnectClock

private theorem sccPreserverFinishBound {n : ℕ} (backward : Bool) (graph demands : List (SccPreserverArc n))
    (suffix : SccPreserverWord) :
    let f := sccPreserverSeparatedFields backward graph demands suffix
    let raw := steinerUnarySccConnectorGraphWord graph
    let C := encodeSteinerUnaryCutRowStream (steinerSccConnectorRows graph.toFinset)
    let size := (encodeSteinerUnarySccCondensation graph []).length+(encodeSteinerUnaryCutRowStream demands).length
    (2*f.labels.length+2)+1+(3*f.selected.length+4)+steinerUnarySccLiftBatchClock.eval (f.crossings.length+f.selected.length)+
      (2*raw.length+3*f.labels.length+steinerUnarySccConnectorGraphClock.eval (raw.length+f.labels.length)+7)+(2*C.length+3)≤
      sccPreserverLiftAndConnectClock.eval size := by
  intro f raw C size
  have rawWidth : raw.length=n+1+(encodeSteinerUnaryCutRowStream graph).length := by
    change (steinerUnaryOriginalLateGraph graph).length=_
    rw [steinerUnaryOriginalLateGraph_dimension_and_rows]
    simp only [encodeSteinerUnaryAllVertexCandidates,encodeSteinerUnaryCutRowStream,List.length_append,
      List.length_replicate,List.length_cons]
    omega
  have rawFits : raw.length≤size := by
    change (steinerUnaryOriginalLateGraph graph).length≤(steinerUnaryOriginalLateGraph graph++[sccPreserverDivider]).length+
      (encodeSteinerUnaryCutRowStream demands).length
    simp only [List.length_append,List.length_singleton]
    omega
  have nFits : n≤size := by omega
  have square : n^2≤size^2 := Nat.pow_le_pow_left nFits 2
  have cube : n^3≤size^3 := Nat.pow_le_pow_left nFits 3
  have labelsFit : f.labels.length≤2*size^2 := (steinerUnarySccOriginalConnectorTable_length_le graph).trans (Nat.mul_le_mul_left 2 square)
  let keys := steinerUnarySccDemandReplayRows backward graph demands
  have keyCount : keys.length≤n^2 := sccPreserverSelectedCount backward graph demands
  have selectedFit : f.selected.length≤2*size^3 := by
    change (encodeSteinerUnaryCutRowStream keys).length≤_
    calc
      _ ≤ 2*n*keys.length := steinerUnaryCutRowStream_length_le keys
      _ ≤ 2*n*n^2 := Nat.mul_le_mul_left _ keyCount
      _ = 2*n^3 := by ring
      _ ≤ _ := Nat.mul_le_mul_left 2 cube
  have originalFits : (encodeSteinerUnarySccGraphCrossing graph []).length≤size := by
    change (encodeSteinerUnarySccCondensation graph []).length≤_
    exact Nat.le_add_right _ _
  have crossingsFit : f.crossings.length≤size+2*size^2 := by
    change (steinerUnarySccGraphCrossingAnswer graph).reverse.length≤_
    rw [List.length_reverse]
    exact (steinerUnarySccGraphCrossingAnswer_length_le graph).trans
      (Nat.add_le_add originalFits (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left originalFits 2)))
  have connectorFit : C.length≤4*size^2 := by
    calc
      _ ≤ 2*n*(steinerSccConnectorRows graph.toFinset).length := steinerUnaryCutRowStream_length_le _
      _ ≤ 2*n*(2*n) := Nat.mul_le_mul_left _ (steinerSccConnectorRows_exact graph.toFinset).2
      _ = 4*n^2 := by ring
      _ ≤ _ := Nat.mul_le_mul_left 4 square
  have liftTick : steinerUnarySccLiftBatchClock.eval (f.crossings.length+f.selected.length)≤
      steinerUnarySccLiftBatchClock.eval (2*size^3+2*size^2+size) := sccPreserverClockMono _ (by omega)
  have connectorTick : steinerUnarySccConnectorGraphClock.eval (raw.length+f.labels.length)≤
      steinerUnarySccConnectorGraphClock.eval (size+2*size^2) := sccPreserverClockMono _ (by omega)
  simp only [sccPreserverLiftAndConnectClock,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,
    Polynomial.eval_comp,Polynomial.eval_C,Polynomial.eval_X]
  omega

/-- The exact final tape layout on a typed graph and demand prefix. -/
noncomputable def steinerUnarySccPreserverFinal {n : ℕ} (backward : Bool) (graph demands : List (SccPreserverArc n))
    (suffix : SccPreserverWord) : SccPreserverHost.Cfg :=
  let f := sccPreserverSeparatedFields backward graph demands suffix
  let G := graph.toFinset
  let forward := if demands.isEmpty then [] else steinerUnarySccConnectorGraphWord (steinerPresentArcQueries G)
  let backwardGraph := if demands.isEmpty then [] else steinerUnarySccConnectorGraphWord (steinerPresentArcQueries (reverseArcs G))
  let output := encodeSteinerUnaryCutRowStream (steinerUnarySccPreserverRows backward graph demands)
  steinerUnarySccPreserverHalted f.crossings forward f.quotient backwardGraph f.labels suffix f.original f.raw f.bare f.records f.selected output

/-- Execute quotient selection, lift its representatives, and return the original edges in either orientation. -/
noncomputable def steinerUnarySccPreserverMachine_run {n : ℕ} (backward : Bool) (graph demands : List (SccPreserverArc n))
    (suffix : SccPreserverWord) :
    let input := encodeSteinerUnarySccCondensation graph suffix
    let pairs := encodeSteinerUnaryCutRowStream demands
    let size := (encodeSteinerUnarySccCondensation graph []).length+pairs.length
    SccPreserverRun (steinerUnarySccPreserverStart backward input pairs)
      (steinerUnarySccPreserverFinal backward graph demands suffix) (steinerUnarySccPreserverClock.eval size) := by
  intro input pairs size
  let f := sccPreserverSeparatedFields backward graph demands suffix
  let G := graph.toFinset
  let forward := if demands.isEmpty then [] else steinerUnarySccConnectorGraphWord (steinerPresentArcQueries G)
  let backwardGraph := if demands.isEmpty then [] else steinerUnarySccConnectorGraphWord (steinerPresentArcQueries (reverseArcs G))
  let output := encodeSteinerUnaryCutRowStream (steinerUnarySccPreserverRows backward graph demands)
  have select := sccPreserverSelectRun backward graph demands suffix
  have separate := sccPreserverSeparate backward graph demands suffix
  have front := sccPreserverThen select separate
  have bound := sccPreserverFinishBound backward graph demands suffix
  simp only [steinerUnarySccPreserverClock,Polynomial.eval_add]
  cases demands with
  | nil =>
    have halt := sccPreserverPeekEmpty f rfl
    have completed := sccPreserverThen front halt
    refine ⟨completed.toEvalsTo,completed.steps_le_m.trans ?_⟩
    change steinerUnarySccDemandReplayClock.eval size+(2*f.labels.length+2)+1≤_
    dsimp only [f,size,pairs]
    omega
  | cons request later =>
    have gate := sccPreserverPeekReady f (sccPreserverRecordNonempty graph request later)
    have query := sccPreserverPrepareQueries f rfl rfl
    have lift := sccPreserverRunLift backward graph (request::later) suffix
    have connectors := sccPreserverConnectRun backward graph (request::later) suffix
    let C := encodeSteinerUnaryCutRowStream (steinerSccConnectorRows G)
    let L := encodeSteinerUnaryCutRowStream (steinerUnarySccLiftChoices
      (steinerUnarySccCondensationCrossings graph) (steinerUnarySccDemandReplayRows backward graph (request::later)))
    let before := {f with forward,backward := backwardGraph,connectors := C,output := L}
    have emit := sccPreserverAppendConnectors before rfl
    have all := sccPreserverThen (sccPreserverThen (sccPreserverThen
      (sccPreserverThen (sccPreserverThen front gate) query) lift) connectors) emit
    have bytes : C++L=output := by
      change _=encodeSteinerUnaryCutRowStream (steinerSccConnectorRows G++steinerUnarySccLiftChoices
        (steinerUnarySccCondensationCrossings graph) (steinerUnarySccDemandReplayRows backward graph (request::later)))
      simp only [C,L,encodeSteinerUnaryCutRowStream,List.map_append,encodeSteinerUnaryArcRows_append]
    change SccPreserverRun (steinerUnarySccPreserverStart backward input pairs)
      (steinerUnarySccPreserverHalted f.crossings forward f.quotient backwardGraph f.labels suffix f.original f.raw f.bare f.records f.selected (C++L)) _ at all
    rw [bytes] at all
    refine ⟨all.toEvalsTo,all.steps_le_m.trans ?_⟩
    let raw := steinerUnarySccConnectorGraphWord graph
    change steinerUnarySccDemandReplayClock.eval size+(2*f.labels.length+2)+1+(3*f.selected.length+4)+
      steinerUnarySccLiftBatchClock.eval (f.crossings.length+f.selected.length)+
      (2*raw.length+3*f.labels.length+steinerUnarySccConnectorGraphClock.eval (raw.length+f.labels.length)+7)+(2*C.length+3)≤_
    change (2*f.labels.length+2)+1+(3*f.selected.length+4)+steinerUnarySccLiftBatchClock.eval (f.crossings.length+f.selected.length)+
      (2*raw.length+3*f.labels.length+steinerUnarySccConnectorGraphClock.eval (raw.length+f.labels.length)+7)+(2*C.length+3)≤
      sccPreserverLiftAndConnectClock.eval size at bound
    omega

end OnlineReachabilityPreservers
