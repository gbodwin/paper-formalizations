import OnlineReachabilityPreservers.SteinerUnaryArcMaskMachine
import OnlineReachabilityPreservers.SteinerUnaryVertexCandidateRowsMachine

/-! Order the accepted hub set using diagonal membership in the draw rows. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev SeedHubOrderSymbol := SteinerGraphSeedStartSymbol
private abbrev SeedHubOrderWord := List SeedHubOrderSymbol
private abbrev SeedHubOrderTable := steinerUnaryArcTableMachine
private abbrev SeedHubOrderMask := steinerUnaryArcMaskMachine
private def seedHubOrderBoundary : SeedHubOrderSymbol := .inl ()
private def seedHubOrderDrawRows {n : ℕ} (draws : List (Fin n × ℕ)) : List (Fin n × Fin n) :=
  draws.map fun draw => (draw.1,draw.1)
private def seedHubOrderAllRows (n : ℕ) : List (Fin n × Fin n) := (List.finRange n).map fun v => (v,v)

/-- The accepted seed draws give a set of sampled vertices in increasing order. -/
def steinerSortedSeedHubDraws {n : ℕ} (draws : List (Fin n × ℕ)) : List (Fin n) :=
  (List.finRange n).filter (fun v => decide (v ∈ (draws.map Prod.fst).toFinset))

theorem steinerSortedSeedHubDraws_ordered {n : ℕ} (draws : List (Fin n × ℕ)) :
    (steinerSortedSeedHubDraws draws).Pairwise (· ≤ ·) :=
  ((List.pairwise_lt_finRange n).filter _).imp fun less => less.le

theorem steinerSortedSeedHubDraws_toFinset {n : ℕ} (draws : List (Fin n × ℕ)) :
    (steinerSortedSeedHubDraws draws).toFinset = (draws.map Prod.fst).toFinset := by
  ext v
  simp [steinerSortedSeedHubDraws]

private def seedHubOrderTableRequest {n : ℕ} (draws : List (Fin n × ℕ)) : SteinerUnaryArcTable :=
  ((seedHubOrderDrawRows draws).map steinerUnaryArcValues,(seedHubOrderAllRows n).map steinerUnaryArcValues)

/-- Supply the prepared diagonal membership request and a copy of the ordered probe rows. -/
def encodeSteinerUnarySeedHubOrder {n : ℕ} (draws : List (Fin n × ℕ)) : SeedHubOrderWord :=
  (encodeSteinerUnaryArcTable (seedHubOrderTableRequest draws)).map steinerGraphSeedWordSymbol ++
    seedHubOrderBoundary :: encodeSteinerUnaryIntervalVertexSummary (List.finRange n)

private def seedHubOrderMaskSymbol : SteinerArcMaskSymbol → SeedHubOrderSymbol
  | .inl flag => .inr (.inl flag)
  | .inr digit => steinerGraphSeedWordSymbol digit

private def seedHubOrderReadDigit : SeedHubOrderSymbol → Option (Option Bool)
  | .inr (.inr (.inr digit)) => some digit
  | _ => none

private def seedHubOrderReadMask : SeedHubOrderSymbol → Option SteinerArcMaskSymbol
  | .inr (.inl flag) => some (.inl flag)
  | .inr (.inr (.inr digit)) => some (.inr digit)
  | _ => none

private def seedHubOrderFlag (symbol : SeedHubOrderSymbol) : SeedHubOrderSymbol :=
  seedHubOrderMaskSymbol (.inl ((seedHubOrderReadDigit symbol).join.getD false))

private instance : DecidableEq SeedHubOrderSymbol :=
  inferInstanceAs (DecidableEq (Unit ⊕ (Bool ⊕ (Bool ⊕ Option Bool))))
private instance : Fintype SeedHubOrderSymbol := steinerUnaryAllVertexCandidatesMachine.Γk₀Fin
private instance : Fintype SeedHubOrderTable.Λ := SeedHubOrderTable.ΛFin
private instance : Fintype SeedHubOrderTable.σ := SeedHubOrderTable.σFin
private instance : Fintype SeedHubOrderMask.Λ := SeedHubOrderMask.ΛFin
private instance : Fintype SeedHubOrderMask.σ := SeedHubOrderMask.σFin

private inductive SeedHubOrderLabel where
  | split
  | stageTable
  | table (state : SeedHubOrderTable.Λ)
  | markMask
  | archiveFlags
  | withFlags
  | mask (state : SeedHubOrderMask.Λ)
  | finish
  deriving Fintype

private abbrev SeedHubOrderRegister := Option SeedHubOrderSymbol × SeedHubOrderTable.σ × SeedHubOrderMask.σ
private abbrev SeedHubOrderCode := StackMachineTag.Program (Fin 10) SeedHubOrderSymbol SeedHubOrderLabel SeedHubOrderRegister
private def seedHubOrderInitial : SeedHubOrderRegister := (none,SeedHubOrderTable.initialState,SeedHubOrderMask.initialState)
private def seedHubOrderTableSlots : Fin 8 ↪ Fin 10 := Fin.castLEEmb (by decide)
private def seedHubOrderMaskSlots : Fin 4 ↪ Fin 10 where
  toFun port := if port = 0 then 8 else Fin.castLE (by decide : 4 ≤ 10) port
  inj' := by intro a b equal; fin_cases a <;> fin_cases b <;> first | rfl | contradiction

private def seedHubOrderTableTag : StackMachineTag (Option Bool) SeedHubOrderSymbol
    SeedHubOrderTable.Λ SeedHubOrderLabel SeedHubOrderTable.σ SeedHubOrderRegister where
  writeSymbol := steinerGraphSeedWordSymbol
  readSymbol := seedHubOrderReadDigit
  writeLabel := .table
  writeRegister state := (none,state,SeedHubOrderMask.initialState)
  readRegister register := register.2.1
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def seedHubOrderMaskTag : StackMachineTag SteinerArcMaskSymbol SeedHubOrderSymbol
    SeedHubOrderMask.Λ SeedHubOrderLabel SeedHubOrderMask.σ SeedHubOrderRegister where
  writeSymbol := seedHubOrderMaskSymbol
  readSymbol := seedHubOrderReadMask
  writeLabel := .mask
  writeRegister state := (none,SeedHubOrderTable.initialState,state)
  readRegister register := register.2.2
  read_written_symbol value := by cases value <;> rfl
  read_written_register _ := rfl

private def seedHubOrderMove (source destination : Fin 10) (apart : source ≠ destination)
    (sep : Option SeedHubOrderSymbol) (again after : SeedHubOrderLabel) :
    StackPrefixMove (Fin 10) SeedHubOrderSymbol SeedHubOrderLabel SeedHubOrderRegister where
  source := source
  destination := destination
  apart := apart
  delimiter := sep
  insert := []
  again := again
  after := some after
  initial := seedHubOrderInitial
  record symbol := (symbol,SeedHubOrderTable.initialState,SeedHubOrderMask.initialState)
  read := Prod.fst
  read_record _ := rfl

private def seedHubOrderSplit := seedHubOrderMove 8 9 (by decide) (some seedHubOrderBoundary) .split .stageTable
private def seedHubOrderStageTable := seedHubOrderMove 9 4 (by decide) none .stageTable (.table SeedHubOrderTable.main)
private def seedHubOrderWithFlags := seedHubOrderMove 9 8 (by decide) none .withFlags (.mask SeedHubOrderMask.main)
private def seedHubOrderNext (label : SeedHubOrderLabel) : SeedHubOrderCode :=
  load (fun _ => seedHubOrderInitial) (goto fun _ => label)

private def seedHubOrderProgram : SeedHubOrderLabel → SeedHubOrderCode
  | .split => seedHubOrderSplit.code
  | .stageTable => seedHubOrderStageTable.code
  | .table state => StackIndexEmbedding.statement seedHubOrderTableSlots
      (seedHubOrderTableTag.returningStatement .markMask (SeedHubOrderTable.m state))
  | .markMask => push 8 (fun _ => steinerGraphSeedWordSymbol (some false)) (goto fun _ => .archiveFlags)
  | .archiveFlags => pop 4 (fun _ symbol => (symbol,SeedHubOrderTable.initialState,SeedHubOrderMask.initialState)) <|
      branch (fun register => register.1.isSome)
        (push 9 (fun register => seedHubOrderFlag (register.1.getD seedHubOrderBoundary)) (seedHubOrderNext .archiveFlags))
        (seedHubOrderNext .withFlags)
  | .withFlags => seedHubOrderWithFlags.code
  | .mask state => StackIndexEmbedding.statement seedHubOrderMaskSlots
      (seedHubOrderMaskTag.returningStatement .finish (SeedHubOrderMask.m state))
  | .finish => halt

/-- Use the diagonal draw membership table, then retain precisely the marked ordinal probes. -/
abbrev steinerUnarySeedHubOrderMachine : FinTM2 where
  K := Fin 10
  k₀ := 8
  k₁ := 8
  Γ _ := SeedHubOrderSymbol
  Λ := SeedHubOrderLabel
  main := .split
  σ := SeedHubOrderRegister
  initialState := seedHubOrderInitial
  m := seedHubOrderProgram

private abbrev SeedHubOrderHost := steinerUnarySeedHubOrderMachine
private abbrev SeedHubOrderTapes := Fin 10 → SeedHubOrderWord
private def seedHubOrderTapes (live table archive : SeedHubOrderWord) : SeedHubOrderTapes :=
  fun port => if port = 8 then live else if port = 4 then table else if port = 9 then archive else []

private def seedHubOrderCfg (label : Option SeedHubOrderLabel) (tapes : SeedHubOrderTapes) : SeedHubOrderHost.Cfg :=
  ⟨label,seedHubOrderInitial,tapes⟩
private abbrev SeedHubOrderRun (first last : SeedHubOrderHost.Cfg) (ticks : ℕ) :=
  EvalsToInTime SeedHubOrderHost.step first (some last) ticks

private def seedHubOrderOne {first last : SeedHubOrderHost.Cfg} (step : SeedHubOrderHost.step first = some last) :
    SeedHubOrderRun first last 1 := ⟨⟨1,step⟩,le_rfl⟩
private def seedHubOrderThen {first middle last : SeedHubOrderHost.Cfg} {x y : ℕ}
    (before : SeedHubOrderRun first middle x) (after : SeedHubOrderRun middle last y) : SeedHubOrderRun first last (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ before after

private theorem seedHubOrderSetLive (live table archive word : SeedHubOrderWord) :
    Function.update (seedHubOrderTapes live table archive) 8 word = seedHubOrderTapes word table archive := by
  funext port
  fin_cases port <;> rfl
private theorem seedHubOrderSetTable (live table archive word : SeedHubOrderWord) :
    Function.update (seedHubOrderTapes live table archive) 4 word = seedHubOrderTapes live word archive := by
  funext port
  fin_cases port <;> rfl
private theorem seedHubOrderSetArchive (live table archive word : SeedHubOrderWord) :
    Function.update (seedHubOrderTapes live table archive) 9 word = seedHubOrderTapes live table word := by
  funext port
  fin_cases port <;> rfl

private theorem seedHubOrderSingleton (word : SeedHubOrderWord) :
    seedHubOrderTapes word [] [] = fun port => if port = 8 then word else [] := by
  funext port
  simp only [seedHubOrderTapes,ite_self]

private def seedHubOrderPrepare (digits : List (Option Bool)) (rows : SeedHubOrderWord) :
    let table := digits.map steinerGraphSeedWordSymbol
    SeedHubOrderRun (seedHubOrderCfg (some .split) (seedHubOrderTapes (table ++ seedHubOrderBoundary :: rows) [] []))
      (seedHubOrderCfg (some (.table SeedHubOrderTable.main)) (seedHubOrderTapes rows table [])) (2*digits.length+2) := by
  intro table
  let ready := seedHubOrderTapes (table ++ seedHubOrderBoundary :: rows) [] []
  have valid (symbol : SeedHubOrderSymbol) (present : symbol ∈ table) : seedHubOrderSplit.accept (some symbol) = true := by
    obtain ⟨digit,_,rfl⟩ := List.mem_map.mp present
    change decide (some (steinerGraphSeedWordSymbol digit) ≠ some seedHubOrderBoundary) = true
    exact decide_eq_true (fun h => by cases h)
  have cut := seedHubOrderSplit.run (host := seedHubOrderProgram) rfl table (seedHubOrderBoundary :: rows) ready rfl valid rfl
  change SeedHubOrderRun (seedHubOrderCfg (some .split) ready)
    (seedHubOrderCfg (some .stageTable) (Function.update (Function.update ready 9 (table.reverse ++ [])) 8 rows)) _ at cut
  simp only [ready,seedHubOrderSetArchive,seedHubOrderSetLive,List.append_nil] at cut
  let afterCut := seedHubOrderTapes rows [] table.reverse
  have release := seedHubOrderStageTable.runAll (host := seedHubOrderProgram) rfl table.reverse afterCut rfl rfl
  change SeedHubOrderRun (seedHubOrderCfg (some .stageTable) afterCut)
    (seedHubOrderCfg (some (.table SeedHubOrderTable.main))
      (Function.update (Function.update afterCut 4 (table.reverse.reverse ++ [])) 9 [])) _ at release
  simp only [afterCut,seedHubOrderSetTable,seedHubOrderSetArchive,List.reverse_reverse,List.append_nil,List.length_reverse] at release
  have run := seedHubOrderThen cut release
  convert run using 1
  simp only [table,List.length_map]
  omega

private def seedHubOrderConfigAt {K A L S : Type} [DecidableEq K] (port : K) (register : S)
    (label : Option L) (word : List A) : TM2.Cfg (fun _ : K => A) L S :=
  ⟨label,register,fun k => if k = port then word else []⟩

private noncomputable def seedHubOrderMount {K A L S : Type} [DecidableEq K]
    (slot : K ↪ Fin 10) (inputPort outputPort : K) (base : L → StackMachineTag.Program K A L S)
    (tag : StackMachineTag A SeedHubOrderSymbol L SeedHubOrderLabel S SeedHubOrderRegister)
    (entry : L) (register : S) (regEq : tag.writeRegister register = seedHubOrderInitial)
    (ret : SeedHubOrderLabel) (extra : SeedHubOrderTapes) (vacant : ∀ k, extra (slot k) = [])
    (on : ∀ label, seedHubOrderProgram (tag.writeLabel label) =
      StackIndexEmbedding.statement slot (tag.returningStatement ret (base label))) {input output : List A} {ticks : ℕ}
    (run : EvalsToInTime (TM2.step base) (seedHubOrderConfigAt inputPort register (some entry) input)
      (some (seedHubOrderConfigAt outputPort register none output)) ticks) :
    SeedHubOrderRun (seedHubOrderCfg (some (tag.writeLabel entry)) (Function.update extra (slot inputPort) (input.map tag.writeSymbol)))
      (seedHubOrderCfg (some ret) (Function.update extra (slot outputPort) (output.map tag.writeSymbol))) ticks := by
  have start := StackIndexEmbedding.mountedReturn_mappedSingleton slot tag ret extra vacant
    (seedHubOrderConfigAt inputPort register (some entry) input) inputPort input (tag.writeLabel entry)
    seedHubOrderInitial rfl regEq (fun _ => rfl)
  have stop := StackIndexEmbedding.mountedReturn_mappedSingleton slot tag ret extra vacant
    (seedHubOrderConfigAt outputPort register none output) outputPort output ret
    seedHubOrderInitial rfl regEq (fun _ => rfl)
  have raised := StackIndexEmbedding.mountedReturn_run slot tag ret extra on run
  rw [start,stop] at raised
  exact raised

private noncomputable def seedHubOrderAsk {input output : List (Option Bool)} {ticks : ℕ} (rows : SeedHubOrderWord)
    (run : TM2OutputsInTime SeedHubOrderTable input (some output) ticks) :
    SeedHubOrderRun (seedHubOrderCfg (some (.table SeedHubOrderTable.main))
      (seedHubOrderTapes rows (input.map steinerGraphSeedWordSymbol) []))
      (seedHubOrderCfg (some .markMask) (seedHubOrderTapes rows (output.map steinerGraphSeedWordSymbol) [])) ticks := by
  let extra := seedHubOrderTapes rows [] []
  have blank (port : Fin 8) : extra (seedHubOrderTableSlots port) = [] := by
    have small : (seedHubOrderTableSlots port).val < 8 := port.isLt
    have outside : seedHubOrderTableSlots port ≠ 8 := fun equal => by rw [equal] at small; omega
    simp only [extra,seedHubOrderTapes,outside,ite_false,ite_self]
  have lifted := seedHubOrderMount seedHubOrderTableSlots SeedHubOrderTable.k₀ SeedHubOrderTable.k₁ SeedHubOrderTable.m
    seedHubOrderTableTag SeedHubOrderTable.main SeedHubOrderTable.initialState rfl .markMask extra blank (fun _ => rfl) run
  change SeedHubOrderRun (seedHubOrderCfg (some (.table SeedHubOrderTable.main))
    (Function.update extra 4 (input.map steinerGraphSeedWordSymbol)))
    (seedHubOrderCfg (some .markMask) (Function.update extra 4 (output.map steinerGraphSeedWordSymbol))) ticks at lifted
  simpa only [extra,seedHubOrderSetTable] using lifted

private def seedHubOrderFlagDigit (flag : Bool) : SeedHubOrderSymbol := steinerGraphSeedWordSymbol (some flag)
private def seedHubOrderFlagMark (flag : Bool) : SeedHubOrderSymbol := seedHubOrderMaskSymbol (.inl flag)

private def seedHubOrderSaveFlags (flags : List Bool) (live archive : SeedHubOrderWord) :
    SeedHubOrderRun (seedHubOrderCfg (some .archiveFlags) (seedHubOrderTapes live (flags.map seedHubOrderFlagDigit) archive))
      (seedHubOrderCfg (some .withFlags) (seedHubOrderTapes live [] ((flags.map seedHubOrderFlagMark).reverse ++ archive)))
      (flags.length+1) := by
  induction flags generalizing archive with
  | nil =>
    apply seedHubOrderOne
    change some (seedHubOrderCfg (some .withFlags) (Function.update (seedHubOrderTapes live [] archive) 4 [])) = _
    rw [seedHubOrderSetTable]
    rfl
  | cons flag rest previous =>
    let source := seedHubOrderTapes live (seedHubOrderFlagDigit flag :: rest.map seedHubOrderFlagDigit) archive
    have first : SeedHubOrderRun (seedHubOrderCfg (some .archiveFlags) source)
        (seedHubOrderCfg (some .archiveFlags) (seedHubOrderTapes live (rest.map seedHubOrderFlagDigit)
          (seedHubOrderFlagMark flag :: archive))) 1 := by
      apply seedHubOrderOne
      change some (seedHubOrderCfg (some .archiveFlags) (Function.update (Function.update source 4
        (rest.map seedHubOrderFlagDigit)) 9 (seedHubOrderFlagMark flag :: archive))) = _
      simp only [source,seedHubOrderSetTable,seedHubOrderSetArchive]
    have run := seedHubOrderThen first (previous (seedHubOrderFlagMark flag :: archive))
    simpa only [source,List.map_cons,List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,Nat.add_comm 1] using run

private def seedHubOrderFrameMask (flags : List Bool) (rows : SeedHubOrderWord) :
    let marked := steinerGraphSeedWordSymbol (some false) :: rows
    SeedHubOrderRun (seedHubOrderCfg (some .markMask) (seedHubOrderTapes rows (flags.map seedHubOrderFlagDigit) []))
      (seedHubOrderCfg (some (.mask SeedHubOrderMask.main)) (seedHubOrderTapes (flags.map seedHubOrderFlagMark ++ marked) [] []))
      (2*flags.length+3) := by
  intro marked
  let flagsWord := flags.map seedHubOrderFlagMark
  have first : SeedHubOrderRun (seedHubOrderCfg (some .markMask) (seedHubOrderTapes rows (flags.map seedHubOrderFlagDigit) []))
      (seedHubOrderCfg (some .archiveFlags) (seedHubOrderTapes marked (flags.map seedHubOrderFlagDigit) [])) 1 := by
    apply seedHubOrderOne
    change some (seedHubOrderCfg (some .archiveFlags) (Function.update (seedHubOrderTapes rows (flags.map seedHubOrderFlagDigit) []) 8 marked)) = _
    simp only [seedHubOrderSetLive]
  have archive := seedHubOrderSaveFlags flags marked []
  simp only [List.append_nil] at archive
  let tapes := seedHubOrderTapes marked [] flagsWord.reverse
  have release := seedHubOrderWithFlags.runAll (host := seedHubOrderProgram) rfl flagsWord.reverse tapes rfl rfl
  change SeedHubOrderRun (seedHubOrderCfg (some .withFlags) tapes)
    (seedHubOrderCfg (some (.mask SeedHubOrderMask.main)) (Function.update (Function.update tapes 8 (flagsWord.reverse.reverse ++ marked)) 9 [])) _ at release
  simp only [tapes,seedHubOrderSetLive,seedHubOrderSetArchive,List.reverse_reverse,List.length_reverse] at release
  have run := seedHubOrderThen (seedHubOrderThen first archive) release
  convert run using 1
  simp only [flagsWord,List.length_map]
  omega

private noncomputable def seedHubOrderSelect {input output : List SteinerArcMaskSymbol} {ticks : ℕ}
    (run : TM2OutputsInTime SeedHubOrderMask input (some output) ticks) :
    SeedHubOrderRun (seedHubOrderCfg (some (.mask SeedHubOrderMask.main)) (seedHubOrderTapes (input.map seedHubOrderMaskSymbol) [] []))
      (seedHubOrderCfg (some .finish) (seedHubOrderTapes (output.map seedHubOrderMaskSymbol) [] [])) ticks := by
  let extra := seedHubOrderTapes [] [] []
  have blank (port : Fin 4) : extra (seedHubOrderMaskSlots port) = [] := by fin_cases port <;> rfl
  have lifted := seedHubOrderMount seedHubOrderMaskSlots SeedHubOrderMask.k₀ SeedHubOrderMask.k₁ SeedHubOrderMask.m
    seedHubOrderMaskTag SeedHubOrderMask.main SeedHubOrderMask.initialState rfl .finish extra blank (fun _ => rfl) run
  change SeedHubOrderRun (seedHubOrderCfg (some (.mask SeedHubOrderMask.main)) (Function.update extra 8 (input.map seedHubOrderMaskSymbol)))
    (seedHubOrderCfg (some .finish) (Function.update extra 8 (output.map seedHubOrderMaskSymbol))) ticks at lifted
  simpa only [extra,seedHubOrderSetLive] using lifted

private def seedHubOrderSelections {n : ℕ} (draws : List (Fin n × ℕ)) : SteinerArcMaskRequest :=
  (List.finRange n).map fun v => (decide (v ∈ (draws.map Prod.fst).toFinset),(v.val,v.val))

private theorem seedHubOrderDrawMember {n : ℕ} (draws : List (Fin n × ℕ)) (v : Fin n) :
    (v,v) ∈ (seedHubOrderDrawRows draws).toFinset ↔ v ∈ (draws.map Prod.fst).toFinset := by
  simp only [seedHubOrderDrawRows,List.mem_toFinset,List.mem_map,Prod.mk.injEq,and_self]

private theorem seedHubOrderTableFlags {n : ℕ} (draws : List (Fin n × ℕ)) :
    (seedHubOrderAllRows n).map (fun arc => some (decide (arc ∈ (seedHubOrderDrawRows draws).toFinset))) =
      ((seedHubOrderSelections draws).map Prod.fst).map some := by
  simp only [seedHubOrderAllRows,seedHubOrderSelections,List.map_map,Function.comp_def,seedHubOrderDrawMember]

private theorem seedHubOrderMaskProbes {n : ℕ} (draws : List (Fin n × ℕ)) :
    (seedHubOrderSelections draws).map Prod.snd = (seedHubOrderAllRows n).map steinerUnaryArcValues := by
  simp only [seedHubOrderSelections,seedHubOrderAllRows,List.map_map,Function.comp_def,steinerUnaryArcValues]

private theorem seedHubOrderMaskInput {n : ℕ} (draws : List (Fin n × ℕ)) :
    (encodeSteinerUnaryArcMask (seedHubOrderSelections draws)).map seedHubOrderMaskSymbol =
      ((seedHubOrderSelections draws).map Prod.fst).map seedHubOrderFlagMark ++
        steinerGraphSeedWordSymbol (some false) :: encodeSteinerUnaryIntervalVertexSummary (List.finRange n) := by
  let request := seedHubOrderSelections draws
  change ((request.map (fun row : Bool × (ℕ × ℕ) => (Sum.inl row.1 : SteinerArcMaskSymbol))) ++
    (Sum.inr (some false) : SteinerArcMaskSymbol) ::
    (encodeSteinerUnaryArcRows (request.map Prod.snd)).map Sum.inr).map seedHubOrderMaskSymbol = _
  simp only [List.map_append,List.map_cons,List.map_map,Function.comp_def,seedHubOrderFlagMark]
  have probes : request.map Prod.snd = (seedHubOrderAllRows n).map steinerUnaryArcValues := seedHubOrderMaskProbes draws
  rw [probes]
  rfl

private theorem seedHubOrderMaskOutput {n : ℕ} (draws : List (Fin n × ℕ)) :
    (steinerUnaryArcMaskAnswer (seedHubOrderSelections draws)).map seedHubOrderMaskSymbol =
      encodeSteinerUnaryIntervalVertexSummary (steinerSortedSeedHubDraws draws) := by
  let request := seedHubOrderSelections draws
  have keep : (request.filterMap fun (flag,row) => if flag then some row else none) =
      (steinerSortedSeedHubDraws draws).map (fun v => (v.val,v.val)) := by
    dsimp only [request,seedHubOrderSelections,steinerSortedSeedHubDraws]
    generalize List.finRange n = vertices
    induction vertices with
    | nil => rfl
    | cons v rest previous =>
      by_cases selected : v ∈ (draws.map Prod.fst).toFinset <;> simp [selected,previous]
  change ((encodeSteinerUnaryArcRows (request.filterMap fun (flag,row) => if flag then some row else none)).map
    (Sum.inr : Option Bool → SteinerArcMaskSymbol)).map seedHubOrderMaskSymbol = _
  rw [keep]
  simp only [encodeSteinerUnaryIntervalVertexSummary,encodeSteinerUnaryCutRowStream,List.map_map,Function.comp_def,
    steinerUnaryArcValues,seedHubOrderMaskSymbol]

/-- Return the exact sorted sample candidates. The bound is quadratic in the prepared input length. -/
noncomputable def steinerUnarySeedHubOrderMachine_run {n : ℕ} (draws : List (Fin n × ℕ)) :
    let input := encodeSteinerUnarySeedHubOrder draws
    let output := encodeSteinerUnaryIntervalVertexSummary (steinerSortedSeedHubDraws draws)
    let size := input.length
    TM2OutputsInTime steinerUnarySeedHubOrderMachine input (some output) (5*size^2+21*size+11) := by
  intro input output size
  let table := encodeSteinerUnaryArcTable (seedHubOrderTableRequest draws)
  let probes := encodeSteinerUnaryIntervalVertexSummary (List.finRange n)
  let request := seedHubOrderSelections draws
  let flags := request.map Prod.fst
  let mask := encodeSteinerUnaryArcMask request
  have prepared := seedHubOrderPrepare table probes
  have query := seedHubOrderAsk probes (steinerUnaryArcTableMachine_finset (seedHubOrderDrawRows draws) (seedHubOrderAllRows n))
  have digits : (((seedHubOrderSelections draws).map Prod.fst).map some).map steinerGraphSeedWordSymbol =
      flags.map seedHubOrderFlagDigit := by
    simp only [flags,request,List.map_map,Function.comp_def,seedHubOrderFlagDigit]
  rw [seedHubOrderTableFlags,digits] at query
  have marked := seedHubOrderFrameMask flags probes
  have select := seedHubOrderSelect (steinerUnaryArcMaskMachine_run request)
  rw [seedHubOrderMaskInput draws,seedHubOrderMaskOutput draws] at select
  have halt : SeedHubOrderRun (seedHubOrderCfg (some .finish) (seedHubOrderTapes output [] []))
      (seedHubOrderCfg none (seedHubOrderTapes output [] [])) 1 := seedHubOrderOne rfl
  have joined := seedHubOrderThen (seedHubOrderThen (seedHubOrderThen (seedHubOrderThen prepared query) marked) select) halt
  change SeedHubOrderRun (seedHubOrderCfg (some .split) (seedHubOrderTapes input [] []))
    (seedHubOrderCfg none (seedHubOrderTapes output [] []))
    (2*table.length+2+(5*table.length^2+14*table.length+4)+(2*flags.length+3)+(3*mask.length+1)+1) at joined
  have begin : seedHubOrderCfg (some .split) (seedHubOrderTapes input [] []) = initList SeedHubOrderHost input :=
    congrArg (TM2.Cfg.mk (some SeedHubOrderLabel.split) seedHubOrderInitial) (seedHubOrderSingleton input)
  have stop : seedHubOrderCfg none (seedHubOrderTapes output [] []) = haltList SeedHubOrderHost output :=
    congrArg (TM2.Cfg.mk none seedHubOrderInitial) (seedHubOrderSingleton output)
  rw [begin,stop] at joined
  have whole : size = table.length + 1 + probes.length := by
    simp only [size,input,encodeSteinerUnarySeedHubOrder,table,probes,List.length_map,List.length_append,List.length_cons]
    omega
  have flagCount : flags.length = (seedHubOrderTableRequest draws).2.length := by
    simp only [flags,request,seedHubOrderSelections,seedHubOrderTableRequest,seedHubOrderAllRows,List.length_map]
  have flagsFit : flags.length ≤ table.length := by
    have rowsFit := steinerUnaryArcRows_count_le_frame (seedHubOrderTableRequest draws).2
    rw [flagCount]
    change _ ≤ (encodeSteinerUnaryArcRows (seedHubOrderTableRequest draws).1 ++ some false ::
      encodeSteinerUnaryArcRows (seedHubOrderTableRequest draws).2).length
    simp only [List.length_append,List.length_cons]
    omega
  have maskSize : mask.length = flags.length + 1 + probes.length := by
    have lengths := congrArg List.length (seedHubOrderMaskInput draws)
    simp only [List.length_map,List.length_cons,List.length_append] at lengths
    change mask.length = request.length + (probes.length+1) at lengths
    have same : flags.length = request.length := List.length_map Prod.fst
    omega
  have square : table.length^2 ≤ size^2 := Nat.pow_le_pow_left (by omega) _
  exact ⟨joined.toEvalsTo,joined.steps_le_m.trans (by omega)⟩

end OnlineReachabilityPreservers
