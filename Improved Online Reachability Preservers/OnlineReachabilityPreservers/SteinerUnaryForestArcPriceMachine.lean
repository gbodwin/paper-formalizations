import OnlineReachabilityPreservers.SteinerUnaryForestHistoryGateMachine
import OnlineReachabilityPreservers.SteinerUnaryGraphMetricPriceMachine
import OnlineReachabilityPreservers.SteinerStackMountedReturn

/-! Evaluate the original-graph queries for one structural forest candidate. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

/-- Tag the history and final-price packets separately from the graph and gate symbols. -/
abbrev SteinerForestArcPriceSymbol := Bool ⊕ SteinerForestHistoryGateSymbol
private abbrev ArcPriceSymbol := SteinerForestArcPriceSymbol
private def arcPriceGraphSymbol (symbol : SteinerUnaryCappedRowsSymbol) : ArcPriceSymbol := Sum.inr (Sum.inr symbol)
private def arcPriceEnd : ArcPriceSymbol := Sum.inr (Sum.inl ())
private def arcPriceFinalBoundary : ArcPriceSymbol := arcPriceGraphSymbol (Sum.inr none)

private def arcPriceQuery {n : ℕ} (graph : List (Fin n × Fin n)) (pair : Fin n × Fin n) : List ArcPriceSymbol :=
  (encodeSteinerUnaryGraphMetricPrice graph pair.1 pair.2).map arcPriceGraphSymbol

private def arcPricePacket {n : ℕ} (graph : List (Fin n × Fin n)) (last : Bool) (pair : Fin n × Fin n) :
    List ArcPriceSymbol :=
  Sum.inl last::(arcPriceQuery graph pair++[arcPriceEnd])

/-- Supply each directed history lookup and mark the separate final price lookup. -/
def encodeSteinerUnaryForestArcPrice {n : ℕ} (graph : List (Fin n × Fin n))
    (history : List (Fin n × Fin n)) (price : Fin n × Fin n) : List SteinerForestArcPriceSymbol :=
  history.flatMap (arcPricePacket graph false)++arcPricePacket graph true price

private def arcPriceValue {n : ℕ} (graph : List (Fin n × Fin n)) (pair : Fin n × Fin n) : Option ℕ :=
  steinerBoundedMetricPrice n (some (hops graph.toFinset pair.1 pair.2))

/-- The result is the exact final price guarded by all of the history reachability lookups. -/
def steinerUnaryForestArcPriceAnswer {n : ℕ} (graph : List (Fin n × Fin n))
    (history : List (Fin n × Fin n)) (price : Fin n × Fin n) : List SteinerForestArcPriceSymbol :=
  (steinerUnaryForestHistoryGateAnswer (history.map (arcPriceValue graph)) (arcPriceValue graph price)).map Sum.inr

private abbrev ArcPriceGraph := steinerUnaryGraphMetricPriceMachine
private abbrev ArcPriceGate := steinerUnaryForestHistoryGateMachine

private instance : Fintype ArcPriceGraph.Λ := ArcPriceGraph.ΛFin
private instance : Fintype ArcPriceGraph.σ := ArcPriceGraph.σFin
private instance : Fintype ArcPriceGate.Λ := ArcPriceGate.ΛFin
private instance : Fintype ArcPriceGate.σ := ArcPriceGate.σFin

private inductive ArcPriceLabel where
  | next | read (last : Bool) | feed (last : Bool)
  | graph (last : Bool) (label : ArcPriceGraph.Λ)
  | markPrice | record (last : Bool) | restoreArchive
  | gate (label : ArcPriceGate.Λ) | finish
  deriving Fintype

private abbrev ArcPriceRegister := Option ArcPriceSymbol × ArcPriceGraph.σ × ArcPriceGate.σ
private abbrev ArcPriceCode := StackMachineTag.Program (Fin 26) ArcPriceSymbol ArcPriceLabel ArcPriceRegister

private def arcPriceInitial : ArcPriceRegister := (none,ArcPriceGraph.initialState,ArcPriceGate.initialState)
private def arcPriceGoto (label : ArcPriceLabel) : ArcPriceCode := load (fun _ => arcPriceInitial) (goto fun _ => label)
private def arcPriceHalt : ArcPriceCode := load (fun _ => arcPriceInitial) halt
private def arcPricePop (slot : Fin 26) (rest : ArcPriceCode) : ArcPriceCode :=
  pop slot (fun _ seen => (seen,ArcPriceGraph.initialState,ArcPriceGate.initialState)) rest
private def arcPriceKeep (slot : Fin 26) (rest : ArcPriceCode) : ArcPriceCode :=
  push slot (fun r => r.1.getD arcPriceEnd) rest

private def arcPriceLastPacket : Option ArcPriceSymbol → Bool
  | some (.inl true) => true
  | _ => false

private def arcPriceIsRaw : Option ArcPriceSymbol → Bool
  | some (.inr (.inr _)) => true
  | _ => false

private def arcPriceGraphSlots : Fin 20 ↪ Fin 26 where
  toFun i := i.castLE (by decide)
  inj' := fun _ _ same => Fin.ext (congrArg (Fin.val : Fin 26 → ℕ) same)

private def arcPriceGateSlots : Fin 3 ↪ Fin 26 where
  toFun := ![20,21,22]
  inj' := by intro a b equal; fin_cases a <;> fin_cases b <;> simp_all

private def arcPriceGraphTag (last : Bool) :
    StackMachineTag SteinerUnaryCappedRowsSymbol ArcPriceSymbol ArcPriceGraph.Λ ArcPriceLabel
      ArcPriceGraph.σ ArcPriceRegister where
  writeSymbol := arcPriceGraphSymbol
  readSymbol
    | .inr (.inr raw) => some raw
    | _ => none
  writeLabel := .graph last
  writeRegister r := (none,r,ArcPriceGate.initialState)
  readRegister r := r.2.1
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def arcPriceGateTag :
    StackMachineTag SteinerForestHistoryGateSymbol ArcPriceSymbol ArcPriceGate.Λ ArcPriceLabel
      ArcPriceGate.σ ArcPriceRegister where
  writeSymbol := Sum.inr
  readSymbol
    | .inr raw => some raw
    | _ => none
  writeLabel := .gate
  writeRegister r := (none,ArcPriceGraph.initialState,r)
  readRegister r := r.2.2
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def arcPriceGraphReturn (last : Bool) : ArcPriceLabel := if last then .markPrice else .record false

private def arcPriceProgram : ArcPriceLabel → ArcPriceCode
  | .next => arcPricePop 23 <| branch (fun r => arcPriceLastPacket r.1)
      (arcPriceGoto (.read true)) (arcPriceGoto (.read false))
  | .read last => arcPricePop 23 <| branch (fun r => arcPriceIsRaw r.1)
      (arcPriceKeep 24 (arcPriceGoto (.read last))) (arcPriceGoto (.feed last))
  | .feed last => arcPricePop 24 <| branch (fun r => r.1.isSome)
      (arcPriceKeep 5 (arcPriceGoto (.feed last))) (arcPriceGoto (.graph last ArcPriceGraph.main))
  | .graph last label => StackIndexEmbedding.statement arcPriceGraphSlots
      ((arcPriceGraphTag last).returningStatement (arcPriceGraphReturn last) (ArcPriceGraph.m label))
  | .markPrice => push 25 (fun _ => arcPriceFinalBoundary) (arcPriceGoto (.record true))
  | .record last => arcPricePop 19 <| branch (fun r => r.1.isSome) (arcPriceKeep 25 (arcPriceGoto (.record last)))
      (if last then arcPriceGoto .restoreArchive else push 25 (fun _ => arcPriceEnd) (arcPriceGoto .next))
  | .restoreArchive => arcPricePop 25 <| branch (fun r => r.1.isSome)
      (arcPriceKeep 20 (arcPriceGoto .restoreArchive)) (arcPriceGoto (.gate ArcPriceGate.main))
  | .gate label => StackIndexEmbedding.statement arcPriceGateSlots
      (arcPriceGateTag.returningStatement .finish (ArcPriceGate.m label))
  | .finish => arcPriceHalt

/-- Run the original-graph price query for each history link and the final price. -/
abbrev steinerUnaryForestArcPriceMachine : FinTM2 where
  K := Fin 26
  k₀ := 23
  k₁ := 22
  Γ _ := ArcPriceSymbol
  Λ := ArcPriceLabel
  σ := ArcPriceRegister
  m := arcPriceProgram
  main := .next
  initialState := arcPriceInitial

private abbrev ArcPriceTapes := Fin 26 → List ArcPriceSymbol
private def arcPriceEmpty : ArcPriceTapes := fun _ => []

private def arcPricePassive (pending archive : List ArcPriceSymbol) : ArcPriceTapes :=
  Function.update (Function.update arcPriceEmpty 23 pending) 25 archive

private def arcPriceCfg (label : Option ArcPriceLabel) (tapes : ArcPriceTapes) :
    steinerUnaryForestArcPriceMachine.Cfg :=
  ⟨label,arcPriceInitial,tapes⟩

private abbrev ArcPriceRun (a b : steinerUnaryForestArcPriceMachine.Cfg) (clock : ℕ) :=
  EvalsToInTime steinerUnaryForestArcPriceMachine.step a (some b) clock
private def arcPriceOne {a b : steinerUnaryForestArcPriceMachine.Cfg}
    (step : steinerUnaryForestArcPriceMachine.step a = some b) : ArcPriceRun a b 1 := ⟨⟨1,step⟩,le_rfl⟩
private def arcPriceThen {a b c : steinerUnaryForestArcPriceMachine.Cfg} {x y : ℕ}
    (first : ArcPriceRun a b x) (next : ArcPriceRun b c y) : ArcPriceRun a c (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ first next
private def arcPriceWithin {a b : steinerUnaryForestArcPriceMachine.Cfg} {x y : ℕ}
    (run : ArcPriceRun a b x) (fits : x ≤ y) : ArcPriceRun a b y := ⟨run.toEvalsTo,run.steps_le_m.trans fits⟩

private inductive ArcPriceTransfer where
  | feed (last : Bool) | record (last : Bool) | restore

private def arcPriceTransferLabel : ArcPriceTransfer → ArcPriceLabel
  | .feed last => .feed last
  | .record last => .record last
  | .restore => .restoreArchive

private def arcPriceTransferSource : ArcPriceTransfer → Fin 26
  | .feed _ => 24
  | .record _ => 19
  | .restore => 25

private def arcPriceTransferDestination : ArcPriceTransfer → Fin 26
  | .feed _ => 5
  | .record _ => 25
  | .restore => 20

private def arcPriceTransferAfter : ArcPriceTransfer → ArcPriceLabel
  | .feed last => .graph last ArcPriceGraph.main
  | .record false => .next
  | .record true => .restoreArchive
  | .restore => .gate ArcPriceGate.main

private def arcPriceTransferClose (move : ArcPriceTransfer) (tapes : ArcPriceTapes) : ArcPriceTapes :=
  match move with
  | .record false => Function.update tapes 25 (arcPriceEnd::tapes 25)
  | _ => tapes

private def arcPriceTransferEndCode : ArcPriceTransfer → ArcPriceCode
  | .feed last => arcPriceGoto (.graph last ArcPriceGraph.main)
  | .record last => if last then arcPriceGoto .restoreArchive else push 25 (fun _ => arcPriceEnd) (arcPriceGoto .next)
  | .restore => arcPriceGoto (.gate ArcPriceGate.main)

private theorem arcPriceTransferCode (move : ArcPriceTransfer) :
    arcPriceProgram (arcPriceTransferLabel move) =
      arcPricePop (arcPriceTransferSource move) (branch (fun r => r.1.isSome)
        (arcPriceKeep (arcPriceTransferDestination move) (arcPriceGoto (arcPriceTransferLabel move)))
        (arcPriceTransferEndCode move)) := by
  cases move <;> rfl

private theorem arcPriceTransferApart (move : ArcPriceTransfer) :
    arcPriceTransferSource move ≠ arcPriceTransferDestination move := by
  cases move <;> decide +revert

private theorem arcPriceMoveOne (move : ArcPriceTransfer) (symbol : ArcPriceSymbol) (rest : List ArcPriceSymbol)
    (tapes : ArcPriceTapes) :
    steinerUnaryForestArcPriceMachine.step
      (arcPriceCfg (some (arcPriceTransferLabel move)) (Function.update tapes (arcPriceTransferSource move) (symbol::rest))) =
      some (arcPriceCfg (some (arcPriceTransferLabel move))
        (Function.update (Function.update tapes (arcPriceTransferDestination move)
          (symbol::tapes (arcPriceTransferDestination move))) (arcPriceTransferSource move) rest)) := by
  change some (TM2.stepAux (arcPriceProgram (arcPriceTransferLabel move)) arcPriceInitial
    (Function.update tapes (arcPriceTransferSource move) (symbol::rest))) = _
  rw [arcPriceTransferCode]
  simp only [arcPricePop,arcPriceKeep,arcPriceGoto,TM2.stepAux,Function.update_self,Function.update_idem,
    List.head?_cons,List.tail_cons,Option.isSome_some,Option.getD_some,Bool.cond_true]
  rw [Function.update_of_ne (arcPriceTransferApart move).symm,Function.update_comm (arcPriceTransferApart move)]
  rfl

private theorem arcPriceMoveEnd (move : ArcPriceTransfer) (tapes : ArcPriceTapes) :
    steinerUnaryForestArcPriceMachine.step
      (arcPriceCfg (some (arcPriceTransferLabel move)) (Function.update tapes (arcPriceTransferSource move) [])) =
      some (arcPriceCfg (some (arcPriceTransferAfter move))
        (arcPriceTransferClose move (Function.update tapes (arcPriceTransferSource move) []))) := by
  change some (TM2.stepAux (arcPriceProgram (arcPriceTransferLabel move)) arcPriceInitial
    (Function.update tapes (arcPriceTransferSource move) [])) = _
  rw [arcPriceTransferCode]
  simp only [arcPricePop,TM2.stepAux,Function.update_self,Function.update_idem,List.head?_nil,List.tail_nil,
    Option.isSome_none,Bool.cond_false]
  cases move with
  | feed last => rfl
  | record last => cases last <;> rfl
  | restore => rfl

private def arcPriceMove (move : ArcPriceTransfer) (data : List ArcPriceSymbol) (tapes : ArcPriceTapes) :
    ArcPriceRun
      (arcPriceCfg (some (arcPriceTransferLabel move)) (Function.update tapes (arcPriceTransferSource move) data))
      (arcPriceCfg (some (arcPriceTransferAfter move)) (arcPriceTransferClose move (Function.update
        (Function.update tapes (arcPriceTransferDestination move) (data.reverse++tapes (arcPriceTransferDestination move)))
        (arcPriceTransferSource move) []))) (data.length+1) := by
  induction data generalizing tapes with
  | nil => simpa only [List.reverse_nil,List.nil_append,List.length_nil,Nat.zero_add,Function.update_eq_self]
      using arcPriceOne (arcPriceMoveEnd move tapes)
  | cons symbol data ih =>
    have first := arcPriceOne (arcPriceMoveOne move symbol data tapes)
    have next := ih (Function.update tapes (arcPriceTransferDestination move) (symbol::tapes (arcPriceTransferDestination move)))
    simpa only [Function.update_self,Function.update_idem,List.reverse_cons,List.append_assoc,List.singleton_append,
      List.length_cons,Nat.add_comm] using arcPriceThen first next

private def arcPriceMoveFromEmpty (move : ArcPriceTransfer) (data : List ArcPriceSymbol) (tapes : ArcPriceTapes)
    (blank : tapes (arcPriceTransferSource move) = []) :
    ArcPriceRun (arcPriceCfg (some (arcPriceTransferLabel move)) (Function.update tapes (arcPriceTransferSource move) data))
      (arcPriceCfg (some (arcPriceTransferAfter move)) (arcPriceTransferClose move (Function.update tapes
        (arcPriceTransferDestination move) (data.reverse++tapes (arcPriceTransferDestination move))))) (data.length+1) := by
  let after := Function.update tapes (arcPriceTransferDestination move) (data.reverse++tapes (arcPriceTransferDestination move))
  have clean : after (arcPriceTransferSource move) = [] :=
    (Function.update_of_ne (arcPriceTransferApart move) _ _).trans blank
  have same : Function.update after (arcPriceTransferSource move) [] = after :=
    (congrArg (Function.update after (arcPriceTransferSource move)) clean.symm).trans (Function.update_eq_self _ _)
  have run := arcPriceMove move data tapes
  change ArcPriceRun _ (arcPriceCfg (some (arcPriceTransferAfter move)) (arcPriceTransferClose move
    (Function.update after (arcPriceTransferSource move) []))) _ at run
  rw [same] at run
  exact run

private theorem arcPriceNext (last : Bool) (rest : List ArcPriceSymbol) (tapes : ArcPriceTapes) :
    steinerUnaryForestArcPriceMachine.step (arcPriceCfg (some .next) (Function.update tapes 23 (Sum.inl last::rest))) =
      some (arcPriceCfg (some (.read last)) (Function.update tapes 23 rest)) := by
  change some (TM2.stepAux (arcPriceProgram .next) arcPriceInitial (Function.update tapes 23 (Sum.inl last::rest))) = _
  cases last <;>
    simp only [arcPriceProgram,arcPricePop,TM2.stepAux,Function.update_self,Function.update_idem,List.head?_cons,List.tail_cons,
      arcPriceLastPacket,Bool.cond_true,Bool.cond_false] <;> rfl

private theorem arcPriceReadOne (last : Bool) (raw : SteinerUnaryCappedRowsSymbol) (rest : List ArcPriceSymbol) (tapes : ArcPriceTapes) :
    steinerUnaryForestArcPriceMachine.step
      (arcPriceCfg (some (.read last)) (Function.update tapes 23 (arcPriceGraphSymbol raw::rest))) =
      some (arcPriceCfg (some (.read last))
        (Function.update (Function.update tapes 24 (arcPriceGraphSymbol raw::tapes 24)) 23 rest)) := by
  change some (TM2.stepAux (arcPriceProgram (.read last)) arcPriceInitial
    (Function.update tapes 23 (arcPriceGraphSymbol raw::rest))) = _
  have apart : (23 : Fin 26) ≠ 24 := by decide
  simp only [arcPriceProgram,arcPricePop,arcPriceKeep,arcPriceGoto,TM2.stepAux,Function.update_self,Function.update_idem,
    List.head?_cons,List.tail_cons,Option.getD_some,arcPriceGraphSymbol,arcPriceIsRaw,Bool.cond_true,
    Function.update_of_ne apart.symm,Function.update_comm apart]
  rfl

private theorem arcPriceReadEnd (last : Bool) (rest : List ArcPriceSymbol) (tapes : ArcPriceTapes) :
    steinerUnaryForestArcPriceMachine.step (arcPriceCfg (some (.read last)) (Function.update tapes 23 (arcPriceEnd::rest))) =
      some (arcPriceCfg (some (.feed last)) (Function.update tapes 23 rest)) := by
  change some (TM2.stepAux (arcPriceProgram (.read last)) arcPriceInitial (Function.update tapes 23 (arcPriceEnd::rest))) = _
  simp only [arcPriceProgram,arcPricePop,arcPriceGoto,TM2.stepAux,Function.update_self,Function.update_idem,
    List.head?_cons,List.tail_cons,arcPriceEnd,arcPriceIsRaw,Bool.cond_false]
  rfl

private def arcPriceRead (last : Bool) (word : List SteinerUnaryCappedRowsSymbol) (rest : List ArcPriceSymbol)
    (tapes : ArcPriceTapes) :
    ArcPriceRun (arcPriceCfg (some (.read last)) (Function.update tapes 23 (word.map arcPriceGraphSymbol++arcPriceEnd::rest)))
      (arcPriceCfg (some (.feed last)) (Function.update
        (Function.update tapes 24 ((word.map arcPriceGraphSymbol).reverse++tapes 24)) 23 rest)) (word.length+1) := by
  induction word generalizing tapes with
  | nil => simpa only [List.map_nil,List.reverse_nil,List.nil_append,List.length_nil,Nat.zero_add,Function.update_eq_self]
      using arcPriceOne (arcPriceReadEnd last rest tapes)
  | cons symbol word ih =>
    have first := arcPriceOne (arcPriceReadOne last symbol (word.map arcPriceGraphSymbol++arcPriceEnd::rest) tapes)
    have next := ih (Function.update tapes 24 (arcPriceGraphSymbol symbol::tapes 24))
    simpa only [List.map_cons,List.cons_append,Function.update_self,Function.update_idem,List.reverse_cons,List.append_assoc,
      List.singleton_append,List.nil_append,List.length_cons,Nat.add_comm] using arcPriceThen first next

private theorem arcPriceMark (tapes : ArcPriceTapes) :
    steinerUnaryForestArcPriceMachine.step (arcPriceCfg (some .markPrice) tapes) =
      some (arcPriceCfg (some (.record true)) (Function.update tapes 25 (arcPriceFinalBoundary::tapes 25))) := rfl

private theorem arcPricePending (pending archive word : List ArcPriceSymbol) :
    Function.update (arcPricePassive pending archive) 23 word = arcPricePassive word archive := by
  unfold arcPricePassive
  rw [Function.update_comm (by decide : (25 : Fin 26) ≠ 23),Function.update_idem]

private theorem arcPriceArchive (pending archive word : List ArcPriceSymbol) :
    Function.update (arcPricePassive pending archive) 25 word = arcPricePassive pending word :=
  Function.update_idem ..

private theorem arcPriceArchiveTally (pending archive : List ArcPriceSymbol) :
    arcPricePassive pending archive 25 = archive := Function.update_self ..

private def arcPricePrepareQuery (last : Bool) (raw : List SteinerUnaryCappedRowsSymbol) (pending archive : List ArcPriceSymbol) :
    ArcPriceRun (arcPriceCfg (some .next) (arcPricePassive (Sum.inl last::(raw.map arcPriceGraphSymbol++arcPriceEnd::pending)) archive))
      (arcPriceCfg (some (.graph last ArcPriceGraph.main))
        (Function.update (arcPricePassive pending archive) 5 (raw.map arcPriceGraphSymbol))) (2*raw.length+3) := by
  let dormant := arcPricePassive pending archive
  let tagged := raw.map arcPriceGraphSymbol
  have first := arcPriceOne (arcPriceNext last (tagged++arcPriceEnd::pending) dormant)
  simp only [dormant,arcPricePending] at first
  have read := arcPriceRead last raw pending dormant
  have blank : dormant 24 = [] := rfl
  have apart : (24 : Fin 26) ≠ 23 := by decide
  rw [blank,List.append_nil,Function.update_comm apart] at read
  simp only [dormant,arcPricePending] at read
  have feed := arcPriceMoveFromEmpty (.feed last) tagged.reverse dormant rfl
  change ArcPriceRun (arcPriceCfg (some (.feed last)) (Function.update dormant 24 tagged.reverse))
    (arcPriceCfg (some (.graph last ArcPriceGraph.main)) (Function.update dormant 5 (tagged.reverse.reverse++[]))) _ at feed
  simp only [List.reverse_reverse,List.append_nil,List.length_reverse] at feed
  have all := arcPriceThen (arcPriceThen first read) feed
  have length : tagged.length = raw.length := List.length_map ..
  apply arcPriceWithin all
  omega

private theorem arcPriceMount {K A L S : Type} [DecidableEq K] (slots : K ↪ Fin 26)
    (tag : StackMachineTag A ArcPriceSymbol L ArcPriceLabel S ArcPriceRegister) (returnTo : ArcPriceLabel)
    (passive : ArcPriceTapes) (vacant : ∀ i, passive (slots i) = [])
    (cfg : TM2.Cfg (fun _ : K => A) L S) (port : K) (word : List A) (label : ArcPriceLabel)
    (atLabel : (tag.returningConfiguration returnTo cfg).l = some label)
    (atReg : tag.writeRegister cfg.var = arcPriceInitial)
    (atTapes : ∀ i, cfg.stk i = if i = port then word else []) :
    StackIndexEmbedding.mountedReturn slots tag returnTo passive cfg =
      arcPriceCfg (some label) (Function.update passive (slots port) (word.map tag.writeSymbol)) :=
  StackIndexEmbedding.mountedReturn_mappedSingleton slots tag returnTo passive vacant cfg port word label _
    atLabel atReg atTapes

private noncomputable def arcPriceRunGraph {n : ℕ} (graph : List (Fin n × Fin n)) (pair : Fin n × Fin n)
    (last : Bool) (pending archive : List ArcPriceSymbol) :
    let input := encodeSteinerUnaryGraphMetricPrice graph pair.1 pair.2
    let output := steinerUnaryGraphMetricPriceAnswer graph pair.1 pair.2
    let passive := arcPricePassive pending archive
    ArcPriceRun (arcPriceCfg (some (.graph last ArcPriceGraph.main))
        (Function.update passive 5 (input.map arcPriceGraphSymbol)))
      (arcPriceCfg (some (arcPriceGraphReturn last)) (Function.update passive 19 (output.map arcPriceGraphSymbol)))
      (steinerUnaryGraphMetricPriceTime input.length) := by
  let passive := arcPricePassive pending archive
  let input := encodeSteinerUnaryGraphMetricPrice graph pair.1 pair.2
  let output := steinerUnaryGraphMetricPriceAnswer graph pair.1 pair.2
  let returnTo := arcPriceGraphReturn last
  have vacant (i : Fin 20) : passive (arcPriceGraphSlots i) = [] := by
    have notInput : arcPriceGraphSlots i ≠ 23 := by
      intro eq
      have values := congrArg Fin.val eq
      change i.val = 23 at values
      omega
    have notArchive : arcPriceGraphSlots i ≠ 25 := by
      intro eq
      have values := congrArg Fin.val eq
      change i.val = 25 at values
      omega
    simp [passive,arcPricePassive,notInput,notArchive,arcPriceEmpty]
  have start := arcPriceMount arcPriceGraphSlots (arcPriceGraphTag last) returnTo passive vacant
    (initList ArcPriceGraph input) 5 input (.graph last ArcPriceGraph.main) rfl rfl (fun _ => rfl)
  have finish := arcPriceMount arcPriceGraphSlots (arcPriceGraphTag last) returnTo passive vacant
    (haltList ArcPriceGraph output) 19 output returnTo rfl rfl (fun _ => rfl)
  have run := StackIndexEmbedding.mountedReturn_run arcPriceGraphSlots (arcPriceGraphTag last) returnTo passive
    (base := ArcPriceGraph.m) (host := arcPriceProgram) (fun _ => rfl)
      (steinerUnaryGraphMetricPriceMachine_run graph pair.1 pair.2)
  rw [start,finish] at run
  exact run

private def arcPriceRecordHistory (data pending archive : List ArcPriceSymbol) :
    ArcPriceRun (arcPriceCfg (some (.record false)) (Function.update (arcPricePassive pending archive) 19 data))
      (arcPriceCfg (some .next) (arcPricePassive pending (arcPriceEnd::(data.reverse++archive)))) (data.length+1) := by
  let passive := arcPricePassive pending archive
  have run := arcPriceMoveFromEmpty (.record false) data passive rfl
  change ArcPriceRun (arcPriceCfg (some (.record false)) (Function.update passive 19 data))
    (arcPriceCfg (some .next) (arcPriceTransferClose (.record false)
      (Function.update passive 25 (data.reverse++passive 25)))) _ at run
  simp only [passive,arcPriceTransferClose,Function.update_self,arcPriceArchiveTally,arcPriceArchive] at run
  exact run

private def arcPriceRecordFinal (data archive : List ArcPriceSymbol) :
    ArcPriceRun (arcPriceCfg (some .markPrice) (Function.update (arcPricePassive [] archive) 19 data))
      (arcPriceCfg (some .restoreArchive) (arcPricePassive [] (data.reverse++arcPriceFinalBoundary::archive))) (data.length+2) := by
  let passive := arcPricePassive [] archive
  have mark := arcPriceOne (arcPriceMark (Function.update passive 19 data))
  have apart : (19 : Fin 26) ≠ 25 := by decide
  rw [Function.update_of_ne apart.symm,Function.update_comm apart] at mark
  simp only [passive,arcPriceArchiveTally,arcPriceArchive] at mark
  let tagged := arcPricePassive [] (arcPriceFinalBoundary::archive)
  have run := arcPriceMoveFromEmpty (.record true) data tagged rfl
  change ArcPriceRun (arcPriceCfg (some (.record true)) (Function.update tagged 19 data))
    (arcPriceCfg (some .restoreArchive) (Function.update tagged 25 (data.reverse++tagged 25))) _ at run
  simp only [tagged,arcPriceArchiveTally,arcPriceArchive] at run
  simpa only [Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using arcPriceThen mark run

private theorem arcPriceEmptyUpdate (slot : Fin 26) :
    Function.update arcPriceEmpty slot [] = arcPriceEmpty := Function.update_eq_self slot arcPriceEmpty

private def arcPriceRestoreArchive (archive : List ArcPriceSymbol) :
    ArcPriceRun (arcPriceCfg (some .restoreArchive) (arcPricePassive [] archive))
      (arcPriceCfg (some (.gate ArcPriceGate.main)) (Function.update arcPriceEmpty 20 archive.reverse))
      (archive.length+1) := by
  have run := arcPriceMoveFromEmpty .restore archive arcPriceEmpty rfl
  change ArcPriceRun (arcPriceCfg (some .restoreArchive) (Function.update arcPriceEmpty 25 archive))
    (arcPriceCfg (some (.gate ArcPriceGate.main)) (Function.update arcPriceEmpty 20 (archive.reverse++[]))) _ at run
  simpa only [arcPricePassive,arcPriceEmptyUpdate,List.append_nil] using run

private noncomputable def arcPriceRunGate (history : List (Option ℕ)) (price : Option ℕ) :
    let input := encodeSteinerUnaryForestHistoryGate history price
    let output := steinerUnaryForestHistoryGateAnswer history price
    ArcPriceRun (arcPriceCfg (some (.gate ArcPriceGate.main)) (Function.update arcPriceEmpty 20 (input.map Sum.inr)))
      (arcPriceCfg (some .finish) (Function.update arcPriceEmpty 22 (output.map Sum.inr))) (2*input.length+1) := by
  let input := encodeSteinerUnaryForestHistoryGate history price
  let output := steinerUnaryForestHistoryGateAnswer history price
  have start := arcPriceMount arcPriceGateSlots arcPriceGateTag .finish arcPriceEmpty (fun _ => rfl)
    (initList ArcPriceGate input) 0 input (.gate ArcPriceGate.main) rfl rfl (fun _ => rfl)
  have finish := arcPriceMount arcPriceGateSlots arcPriceGateTag .finish arcPriceEmpty (fun _ => rfl)
    (haltList ArcPriceGate output) 2 output .finish rfl rfl (fun _ => rfl)
  have run := StackIndexEmbedding.mountedReturn_run arcPriceGateSlots arcPriceGateTag .finish arcPriceEmpty
    (base := ArcPriceGate.m) (host := arcPriceProgram) (fun _ => rfl) (steinerUnaryForestHistoryGateMachine_run history price)
  rw [start,finish] at run
  exact run

private def arcPriceReply {n : ℕ} (graph : List (Fin n × Fin n)) (pair : Fin n × Fin n) : List ArcPriceSymbol :=
  (steinerUnaryGraphMetricPriceAnswer graph pair.1 pair.2).map arcPriceGraphSymbol

private def arcPriceHistoryRecord {n : ℕ} (graph : List (Fin n × Fin n)) (pair : Fin n × Fin n) : List ArcPriceSymbol :=
  arcPriceReply graph pair++[arcPriceEnd]

private theorem arcPriceInputForGate {n : ℕ} (graph : List (Fin n × Fin n)) (history : List (Fin n × Fin n))
    (price : Fin n × Fin n) :
    (encodeSteinerUnaryForestHistoryGate (history.map (arcPriceValue graph)) (arcPriceValue graph price)).map Sum.inr =
      history.flatMap (arcPriceHistoryRecord graph)++arcPriceFinalBoundary::arcPriceReply graph price := by
  let record (out : Option ℕ) : List SteinerForestHistoryGateSymbol :=
    (encodeSteinerUnaryMetricPriceResult out).map Sum.inr++[Sum.inl ()]
  change (((history.map (arcPriceValue graph)).flatMap record)++
    Sum.inr (Sum.inr none)::(encodeSteinerUnaryMetricPriceResult (arcPriceValue graph price)).map Sum.inr).map Sum.inr = _
  have transported (e : Fin n × Fin n) : (record (arcPriceValue graph e)).map Sum.inr = arcPriceHistoryRecord graph e := by
    simp only [record,List.map_append,List.map_map,List.map_cons,List.map_nil,arcPriceHistoryRecord,arcPriceReply]
    rfl
  simp only [List.map_append,List.map_cons,List.map_flatMap,List.flatMap_map,List.map_map,transported]
  rfl

private theorem arcPricePacket_length {n : ℕ} (graph : List (Fin n × Fin n)) (last : Bool) (pair : Fin n × Fin n) :
    (arcPricePacket graph last pair).length = (encodeSteinerUnaryGraphMetricPrice graph pair.1 pair.2).length+2 := by
  simp only [arcPricePacket,arcPriceQuery,List.length_cons,List.length_append,List.length_map,List.length_nil]

private theorem arcPriceReply_length_le {n : ℕ} (graph : List (Fin n × Fin n)) (pair : Fin n × Fin n) :
    (arcPriceReply graph pair).length ≤ (encodeSteinerUnaryGraphMetricPrice graph pair.1 pair.2).length := by
  simpa only [arcPriceReply,List.length_map] using steinerUnaryGraphMetricPriceAnswer_length_le graph pair.1 pair.2

private theorem arcPriceHistory_length_le {n : ℕ} (graph : List (Fin n × Fin n)) (history : List (Fin n × Fin n)) :
    (history.flatMap (arcPriceHistoryRecord graph)).length ≤ (history.flatMap (arcPricePacket graph false)).length := by
  induction history with
  | nil => exact le_rfl
  | cons pair rest ih =>
    simp only [List.flatMap_cons,List.length_append]
    apply Nat.add_le_add ?_ ih
    simp only [arcPriceHistoryRecord,List.length_append,List.length_cons,List.length_nil,arcPricePacket_length]
    have fit := arcPriceReply_length_le graph pair
    omega

private theorem arcPriceGate_length_le {n : ℕ} (graph : List (Fin n × Fin n)) (history : List (Fin n × Fin n))
    (price : Fin n × Fin n) :
    (encodeSteinerUnaryForestHistoryGate (history.map (arcPriceValue graph)) (arcPriceValue graph price)).length ≤
      (encodeSteinerUnaryForestArcPrice graph history price).length := by
  have same := congrArg List.length (arcPriceInputForGate graph history price)
  rw [List.length_map,List.length_append,List.length_cons] at same
  rw [same,encodeSteinerUnaryForestArcPrice,List.length_append,arcPricePacket_length]
  have historyFit := arcPriceHistory_length_le graph history
  have reply := arcPriceReply_length_le graph price
  omega

private theorem arcPriceGraphTime_mono : Monotone steinerUnaryGraphMetricPriceTime := by
  intro a b order
  change steinerUnaryGraphMetricPriceTime a ≤ steinerUnaryGraphMetricPriceTime b
  have graph : steinerUnaryGraphHopLookupTime a ≤ steinerUnaryGraphHopLookupTime b := by
    rw [← steinerUnaryGraphHopLookupPolynomial_eval,← steinerUnaryGraphHopLookupPolynomial_eval,
      Polynomial.eval_eq_sum_range,Polynomial.eval_eq_sum_range]
    exact Finset.sum_le_sum (fun _ _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left order _))
  unfold steinerUnaryGraphMetricPriceTime
  omega

private def arcPriceQueryAllowance (size : ℕ) : ℕ :=
  steinerUnaryGraphMetricPriceTime size+3*size+5

private noncomputable def arcPriceRunOne {n : ℕ} (graph : List (Fin n × Fin n)) (last : Bool) (pair : Fin n × Fin n)
    (pending archive : List ArcPriceSymbol) :
    let raw := encodeSteinerUnaryGraphMetricPrice graph pair.1 pair.2
    ArcPriceRun (arcPriceCfg (some .next) (arcPricePassive (arcPricePacket graph last pair++pending) archive))
      (arcPriceCfg (some (arcPriceGraphReturn last)) (Function.update (arcPricePassive pending archive) 19 (arcPriceReply graph pair)))
      (2*raw.length+3+steinerUnaryGraphMetricPriceTime raw.length) := by
  have start := arcPricePrepareQuery last (encodeSteinerUnaryGraphMetricPrice graph pair.1 pair.2) pending archive
  have lookup := arcPriceRunGraph graph pair last pending archive
  simp only [arcPricePacket,List.cons_append,List.append_assoc,arcPriceQuery]
  exact arcPriceThen start lookup

private noncomputable def arcPriceRunHistory {n : ℕ} (graph : List (Fin n × Fin n)) (history : List (Fin n × Fin n))
    (pending archive : List ArcPriceSymbol) (X : ℕ)
    (fits : ∀ pair ∈ history, (encodeSteinerUnaryGraphMetricPrice graph pair.1 pair.2).length ≤ X) :
    ArcPriceRun (arcPriceCfg (some .next) (arcPricePassive (history.flatMap (arcPricePacket graph false)++pending) archive))
      (arcPriceCfg (some .next) (arcPricePassive pending ((history.flatMap (arcPriceHistoryRecord graph)).reverse++archive)))
      (history.length*arcPriceQueryAllowance X) := by
  induction history generalizing archive with
  | nil => simpa only [List.flatMap_nil,List.nil_append,List.reverse_nil,List.length_nil,Nat.zero_mul] using
      (show ArcPriceRun (arcPriceCfg (some .next) (arcPricePassive pending archive))
        (arcPriceCfg (some .next) (arcPricePassive pending archive)) 0 from ⟨⟨0,rfl⟩,le_rfl⟩)
  | cons pair rest ih =>
    let input := encodeSteinerUnaryGraphMetricPrice graph pair.1 pair.2
    let output := arcPriceReply graph pair
    let tail := rest.flatMap (arcPricePacket graph false)++pending
    have first := arcPriceRunOne graph false pair tail archive
    have emit := arcPriceRecordHistory output tail archive
    have left := arcPriceThen first emit
    have fit : input.length ≤ X := fits pair List.mem_cons_self
    have width : output.length ≤ input.length := arcPriceReply_length_le graph pair
    have clock := arcPriceGraphTime_mono fit
    have used : 2*input.length+3+steinerUnaryGraphMetricPriceTime input.length+(output.length+1) ≤
        arcPriceQueryAllowance X := by unfold arcPriceQueryAllowance; omega
    have here := arcPriceWithin left used
    have more := ih (arcPriceEnd::(output.reverse++archive))
      (fun q present => fits q (List.mem_cons_of_mem _ present))
    have all := arcPriceThen here more
    simp only [List.flatMap_cons,List.append_assoc,List.reverse_append,List.length_cons,Nat.succ_mul]
    rw [Nat.add_comm (rest.length*arcPriceQueryAllowance X) (arcPriceQueryAllowance X)]
    simpa only [tail,output,arcPriceHistoryRecord,List.reverse_append,List.reverse_cons,List.reverse_nil,
      List.singleton_append,List.append_assoc,List.nil_append,List.cons_append] using all

private noncomputable def arcPriceRunFinal {n : ℕ} (graph : List (Fin n × Fin n)) (price : Fin n × Fin n)
    (archive : List ArcPriceSymbol) (X : ℕ)
    (fits : (encodeSteinerUnaryGraphMetricPrice graph price.1 price.2).length ≤ X) :
    ArcPriceRun (arcPriceCfg (some .next) (arcPricePassive (arcPricePacket graph true price) archive))
      (arcPriceCfg (some .restoreArchive) (arcPricePassive [] ((arcPriceReply graph price).reverse++arcPriceFinalBoundary::archive)))
      (arcPriceQueryAllowance X) := by
  let raw := encodeSteinerUnaryGraphMetricPrice graph price.1 price.2
  let reply := arcPriceReply graph price
  have first := arcPriceRunOne graph true price [] archive
  rw [List.append_nil] at first
  have store := arcPriceRecordFinal reply archive
  have bound : reply.length ≤ raw.length := arcPriceReply_length_le graph price
  have clock := arcPriceGraphTime_mono fits
  apply arcPriceWithin (arcPriceThen first store)
  change 2*raw.length+3+steinerUnaryGraphMetricPriceTime raw.length+(reply.length+2) ≤ arcPriceQueryAllowance X
  change raw.length ≤ X at fits
  change steinerUnaryGraphMetricPriceTime raw.length ≤ steinerUnaryGraphMetricPriceTime X at clock
  unfold arcPriceQueryAllowance
  omega

private theorem arcPriceCount {n : ℕ} (graph : List (Fin n × Fin n)) (history : List (Fin n × Fin n)) :
    history.length ≤ (history.flatMap (arcPricePacket graph false)).length := by
  induction history with
  | nil => exact le_rfl
  | cons pair rest ih =>
    simp only [List.flatMap_cons,List.length_append,List.length_cons,arcPricePacket_length]
    omega

private theorem arcPricePacket_in_le {n : ℕ} (graph : List (Fin n × Fin n)) (history : List (Fin n × Fin n))
    (pair : Fin n × Fin n) (present : pair ∈ history) :
    (arcPricePacket graph false pair).length ≤ (history.flatMap (arcPricePacket graph false)).length := by
  induction history with
  | nil => exact (List.not_mem_nil present).elim
  | cons head rest ih =>
    rcases List.mem_cons.mp present with rfl | later
    · simp only [List.flatMap_cons,List.length_append]
      exact Nat.le_add_right _ _
    · simp only [List.flatMap_cons,List.length_append]
      exact (ih later).trans (Nat.le_add_left _ _)

private theorem arcPriceInit (word : List ArcPriceSymbol) :
    initList steinerUnaryForestArcPriceMachine word = arcPriceCfg (some .next) (arcPricePassive word []) := by
  apply congrArg (fun tapes : ArcPriceTapes => (⟨some .next,arcPriceInitial,tapes⟩ : steinerUnaryForestArcPriceMachine.Cfg))
  funext slot
  fin_cases slot <;> rfl

private theorem arcPriceDone (word : List ArcPriceSymbol) :
    haltList steinerUnaryForestArcPriceMachine word = arcPriceCfg none (Function.update arcPriceEmpty 22 word) := by
  apply congrArg (fun tapes : ArcPriceTapes => (⟨none,arcPriceInitial,tapes⟩ : steinerUnaryForestArcPriceMachine.Cfg))
  funext slot
  fin_cases slot <;> rfl

/-- Include every native graph query, both archive transfers, and the history gate. -/
def steinerUnaryForestArcPriceTime (size : ℕ) : ℕ :=
  size*arcPriceQueryAllowance size+3*size+3

/-- The candidate price word has length bounded by the complete input frame. -/
theorem steinerUnaryForestArcPriceAnswer_length_le {n : ℕ} (graph : List (Fin n × Fin n))
    (history : List (Fin n × Fin n)) (price : Fin n × Fin n) :
    (steinerUnaryForestArcPriceAnswer graph history price).length ≤ (encodeSteinerUnaryForestArcPrice graph history price).length := by
  rw [steinerUnaryForestArcPriceAnswer,List.length_map]
  exact (steinerUnaryForestHistoryGateAnswer_length_le _ _).trans (arcPriceGate_length_le graph history price)

/-- The composed native run returns the exact local price after its complete directed history. -/
noncomputable def steinerUnaryForestArcPriceMachine_run {n : ℕ} (graph : List (Fin n × Fin n))
    (history : List (Fin n × Fin n)) (price : Fin n × Fin n) :
    let input := encodeSteinerUnaryForestArcPrice graph history price
    TM2OutputsInTime steinerUnaryForestArcPriceMachine input (some (steinerUnaryForestArcPriceAnswer graph history price))
      (steinerUnaryForestArcPriceTime input.length) := by
  let input := encodeSteinerUnaryForestArcPrice graph history price
  let reply := steinerUnaryForestArcPriceAnswer graph history price
  let X := input.length
  let packets := history.flatMap (arcPricePacket graph false)
  let final := arcPricePacket graph true price
  let archiveHistory := (history.flatMap (arcPriceHistoryRecord graph)).reverse
  let archive := (arcPriceReply graph price).reverse++arcPriceFinalBoundary::archiveHistory
  let gateWord := encodeSteinerUnaryForestHistoryGate (history.map (arcPriceValue graph)) (arcPriceValue graph price)
  have total : X = packets.length+final.length := List.length_append ..
  have finalLength : final.length = (encodeSteinerUnaryGraphMetricPrice graph price.1 price.2).length+2 :=
    arcPricePacket_length graph true price
  have count : history.length+1 ≤ X := by
    have historyCount : history.length ≤ packets.length := arcPriceCount graph history
    omega
  have finalFits : (encodeSteinerUnaryGraphMetricPrice graph price.1 price.2).length ≤ X := by omega
  have fits (pair : Fin n × Fin n) (member : pair ∈ history) :
      (encodeSteinerUnaryGraphMetricPrice graph pair.1 pair.2).length ≤ X := by
    have packet := arcPricePacket_in_le graph history pair member
    rw [arcPricePacket_length] at packet
    change _ ≤ packets.length at packet
    omega
  have hist := arcPriceRunHistory graph history final [] X fits
  rw [List.append_nil] at hist
  have last := arcPriceRunFinal graph price archiveHistory X finalFits
  have restore := arcPriceRestoreArchive archive
  have gate := arcPriceRunGate (history.map (arcPriceValue graph)) (arcPriceValue graph price)
  have assembled : archive.reverse = gateWord.map Sum.inr := by
    change _ = (encodeSteinerUnaryForestHistoryGate _ _).map Sum.inr
    rw [arcPriceInputForGate]
    simp only [archive,archiveHistory,List.reverse_append,List.reverse_cons,List.reverse_reverse,List.append_assoc,
      List.singleton_append]
  rw [assembled] at restore
  have halt : ArcPriceRun (arcPriceCfg (some .finish) (Function.update arcPriceEmpty 22 reply))
    (arcPriceCfg none (Function.update arcPriceEmpty 22 reply)) 1 := arcPriceOne rfl
  have all := arcPriceThen (arcPriceThen (arcPriceThen (arcPriceThen hist last) restore) gate) halt
  have archiveLength : archive.length = gateWord.length := by
    calc
      archive.length = archive.reverse.length := List.length_reverse.symm
      _ = gateWord.length := by rw [assembled,List.length_map]
  have small : gateWord.length ≤ X := arcPriceGate_length_le graph history price
  have scans := Nat.mul_le_mul_right (arcPriceQueryAllowance X) count
  rw [Nat.succ_mul] at scans
  change ArcPriceRun (initList _ input) (haltList _ reply) (steinerUnaryForestArcPriceTime X)
  rw [arcPriceInit,arcPriceDone]
  apply arcPriceWithin all
  change history.length*arcPriceQueryAllowance X+arcPriceQueryAllowance X+(archive.length+1)+(2*gateWord.length+1)+1 ≤
    X*arcPriceQueryAllowance X+3*X+3
  omega

/-- The polynomial is uniform in the full ordered graph-query input. -/
noncomputable def steinerUnaryForestArcPriceMachine_polytime :
    TM2ComputableInPolyTime
      (fun input : Σ n : ℕ, List (Fin n × Fin n) × List (Fin n × Fin n) × (Fin n × Fin n) =>
        encodeSteinerUnaryForestArcPrice input.2.1 input.2.2.1 input.2.2.2)
      id (fun input => steinerUnaryForestArcPriceAnswer input.2.1 input.2.2.1 input.2.2.2) where
  tm := steinerUnaryForestArcPriceMachine
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time :=
    let X : Polynomial ℕ := Polynomial.X
    let graph := steinerUnaryGraphHopLookupPolynomial+Polynomial.C 4*X+Polynomial.C 5
    X*(graph+Polynomial.C 3*X+Polynomial.C 5)+Polynomial.C 3*X+Polynomial.C 3
  outputsFun input := by
    simpa only [Equiv.refl,id_eq,List.map_id_fun,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X,
      steinerUnaryGraphHopLookupPolynomial_eval,steinerUnaryForestArcPriceTime,arcPriceQueryAllowance,steinerUnaryGraphMetricPriceTime]
      using steinerUnaryForestArcPriceMachine_run input.2.1 input.2.2.1 input.2.2.2

private theorem arcPricePacketBound {n : ℕ} (graph : List (Fin n × Fin n)) (last : Bool) (pair : Fin n × Fin n) :
    (arcPricePacket graph last pair).length ≤ (encodeSteinerUnaryGraphHopCodes graph).length+3*n+5 := by
  have source := pair.1.isLt
  have target := pair.2.isLt
  rw [arcPricePacket_length]
  simp only [encodeSteinerUnaryGraphMetricPrice,encodeSteinerUnaryRoundCap,encodeSteinerUnaryGraphHopLookup,
    encodeSteinerUnaryRoundPriorVector,List.flatMap_cons,List.flatMap_nil,List.length_append,List.length_cons,
    List.length_replicate,List.length_nil]
  omega

/-- A separate graph query per history level has polynomial framing cost at fixed height. -/
theorem encodeSteinerUnaryForestArcPrice_length_le {n : ℕ} (graph : List (Fin n × Fin n))
    (history : List (Fin n × Fin n)) (price : Fin n × Fin n) :
    (encodeSteinerUnaryForestArcPrice graph history price).length ≤
      (history.length+1)*((encodeSteinerUnaryGraphHopCodes graph).length+3*n+5) := by
  let size := (encodeSteinerUnaryGraphHopCodes graph).length+3*n+5
  have histories : (history.flatMap (arcPricePacket graph false)).length ≤ history.length*size := by
    induction history with
    | nil => exact Nat.zero_le _
    | cons pair rest ih =>
      rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul,Nat.add_comm (rest.length*size) size]
      exact Nat.add_le_add (arcPricePacketBound graph false pair) ih
  change ((history.flatMap (arcPricePacket graph false))++arcPricePacket graph true price).length ≤ (history.length+1)*size
  rw [List.length_append,Nat.succ_mul]
  exact Nat.add_le_add histories (arcPricePacketBound graph true price)

/-- A selected structural candidate yields the exact classified forest price from the original graph. -/
theorem steinerUnaryForestArcPriceAnswer_forest {n h : ℕ} (graph : List (Fin n × Fin n))
    (arc : ForestNetworkVertex (Fin n) h × ForestNetworkVertex (Fin n) h) (history : List (Fin n × Fin n))
    (selected : forestMetricArcQueries arc = some history) :
    steinerUnaryForestArcPriceAnswer graph history (forestMetricArcEndpoints arc) =
      (encodeSteinerUnaryMetricPriceResult (forestMetricArcPriceFromHops (fun e => hops graph.toFinset e.1 e.2) arc)).map
        (fun raw => Sum.inr (Sum.inr raw)) := by
  have exact := steinerUnaryForestHistoryGateAnswer_forest (fun e => hops graph.toFinset e.1 e.2) arc history selected
  dsimp only at exact
  simp only [Fintype.card_fin] at exact
  change steinerUnaryForestHistoryGateAnswer (history.map (arcPriceValue graph)) (arcPriceValue graph (forestMetricArcEndpoints arc)) = _ at exact
  rw [steinerUnaryForestArcPriceAnswer,exact,List.map_map]
  rfl

/-- A larger packet cap allows at least as many transitions for the local price computation. -/
theorem steinerUnaryForestArcPriceTime_mono : Monotone steinerUnaryForestArcPriceTime := by
  intro a b grows
  have graph := arcPriceGraphTime_mono grows
  unfold steinerUnaryForestArcPriceTime arcPriceQueryAllowance
  gcongr

/-- The uniform graph-query polynomial evaluates to the explicit price clock. -/
theorem steinerUnaryForestArcPriceTime_eval (X : ℕ) :
    steinerUnaryForestArcPriceMachine_polytime.time.eval X = steinerUnaryForestArcPriceTime X := by
  simp only [steinerUnaryForestArcPriceMachine_polytime,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,
    Polynomial.eval_X,steinerUnaryGraphHopLookupPolynomial_eval,steinerUnaryForestArcPriceTime,
    arcPriceQueryAllowance,steinerUnaryGraphMetricPriceTime]

end OnlineReachabilityPreservers
