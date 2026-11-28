import OnlineReachabilityPreservers.SteinerStackOutputSize
import OnlineReachabilityPreservers.SteinerUnaryGraphHopTableMachine
import OnlineReachabilityPreservers.SteinerUnaryHopLookupMachine

/-! Compute one exact hop distance from the original graph and a typed request. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev HopQuerySymbol := SteinerUnaryCappedRowsSymbol
private abbrev HopQueryTable := steinerUnaryGraphHopTableMachine
private abbrev HopQueryLookup := steinerUnaryHopLookupMachine
private instance : Fintype HopQueryTable.Λ := HopQueryTable.ΛFin
private instance : Fintype HopQueryTable.σ := HopQueryTable.σFin
private instance : Fintype HopQueryLookup.Λ := HopQueryLookup.ΛFin
private instance : Fintype HopQueryLookup.σ := HopQueryLookup.σFin

private inductive HopQueryLabel where
  | header (second : Bool)
  | table (label : HopQueryTable.Λ)
  | feed
  | lookup (label : HopQueryLookup.Λ)
  deriving Fintype

private abbrev HopQueryRegister := Option HopQuerySymbol × HopQueryTable.σ × HopQueryLookup.σ
private abbrev HopQueryCode := StackMachineTag.Program (Fin 18) HopQuerySymbol HopQueryLabel HopQueryRegister

private def hopQueryInitial : HopQueryRegister := (none,HopQueryTable.initialState,HopQueryLookup.initialState)
private def hopQueryFieldEnd : HopQuerySymbol := Sum.inr none
private def hopQueryTally : HopQuerySymbol := Sum.inr (some true)
private def hopQueryTableStart : HopQueryLabel := .table HopQueryTable.main
private def hopQueryLookupStart : HopQueryLabel := .lookup HopQueryLookup.main

private def hopQueryNext (label : HopQueryLabel) : HopQueryCode :=
  load (fun _ => hopQueryInitial) (goto fun _ => label)
private def hopQueryPop (slot : Fin 18) (rest : HopQueryCode) : HopQueryCode :=
  pop slot (fun _ symbol => (symbol,HopQueryTable.initialState,HopQueryLookup.initialState)) rest
private def hopQueryKeep (slot : Fin 18) (rest : HopQueryCode) : HopQueryCode :=
  push slot (fun r => r.1.getD hopQueryFieldEnd) rest
private def hopQueryHeaderNext (second : Bool) : HopQueryLabel :=
  if second then hopQueryTableStart else .header true

private def hopQueryTableTag :
    StackMachineTag HopQuerySymbol HopQuerySymbol HopQueryTable.Λ HopQueryLabel HopQueryTable.σ HopQueryRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister r := (none,r,HopQueryLookup.initialState)
  readRegister r := r.2.1
  writeLabel := .table
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def hopQueryLookupTag :
    StackMachineTag HopQuerySymbol HopQuerySymbol HopQueryLookup.Λ HopQueryLabel HopQueryLookup.σ HopQueryRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister r := (none,HopQueryTable.initialState,r)
  readRegister r := r.2.2
  writeLabel := .lookup
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def hopQueryTableSlots : Fin 17 ↪ Fin 18 where
  toFun i := ⟨i.val,i.isLt.trans (by decide)⟩
  inj' := fun _ _ same => Fin.ext (congrArg (Fin.val : Fin 18 → ℕ) same)

private def hopQueryLookupSlots : Fin 4 ↪ Fin 18 where
  toFun := ![6,1,2,3]
  inj' := by decide

private def hopQueryTableCode : HopQueryLabel → StackMachineTag.Program (Fin 17) HopQuerySymbol HopQueryLabel HopQueryRegister
  | .table label => hopQueryTableTag.returningStatement .feed (HopQueryTable.m label)
  | _ => halt

private def hopQueryLookupCode : HopQueryLabel → StackMachineTag.Program (Fin 4) HopQuerySymbol HopQueryLabel HopQueryRegister
  | .lookup label => hopQueryLookupTag.statement (HopQueryLookup.m label)
  | _ => halt

private def hopQueryProgram : HopQueryLabel → HopQueryCode
  | .header second => hopQueryPop 5 <| hopQueryKeep 17 <|
      branch (fun r => decide (r.1 = some hopQueryFieldEnd))
        (hopQueryNext (hopQueryHeaderNext second)) (hopQueryNext (.header second))
  | .table label => StackIndexEmbedding.statement hopQueryTableSlots (hopQueryTableCode (.table label))
  | .feed => hopQueryPop 17 <| branch (fun r => r.1.isSome)
      (hopQueryKeep 6 (hopQueryNext .feed)) (hopQueryNext hopQueryLookupStart)
  | .lookup label => StackIndexEmbedding.statement hopQueryLookupSlots (hopQueryLookupCode (.lookup label))

/-- Compute the native graph table, prepend the original request to its
output stack, and look up the requested entry there. -/
abbrev steinerUnaryGraphHopLookupMachine : FinTM2 where
  K := Fin 18
  k₀ := 5
  k₁ := 3
  Γ _ := HopQuerySymbol
  Λ := HopQueryLabel
  main := .header false
  σ := HopQueryRegister
  initialState := hopQueryInitial
  m := hopQueryProgram

private def hopQueryTapes (live table answer saved : List HopQuerySymbol) (i : Fin 18) : List HopQuerySymbol :=
  if i = 5 then live else if i = 6 then table else if i = 3 then answer else if i = 17 then saved else []

private def hopQueryCfg (label : Option HopQueryLabel) (live table answer saved : List HopQuerySymbol) :
    steinerUnaryGraphHopLookupMachine.Cfg :=
  ⟨label,hopQueryInitial,hopQueryTapes live table answer saved⟩

private abbrev HopQueryRun (a b : steinerUnaryGraphHopLookupMachine.Cfg) (time : ℕ) :=
  EvalsToInTime steinerUnaryGraphHopLookupMachine.step a (some b) time

private def hopQueryOne {a b : steinerUnaryGraphHopLookupMachine.Cfg}
    (move : steinerUnaryGraphHopLookupMachine.step a = some b) : HopQueryRun a b 1 := ⟨⟨1,move⟩,le_rfl⟩

private def hopQueryThen {a b c : steinerUnaryGraphHopLookupMachine.Cfg} {x y : ℕ}
    (first : HopQueryRun a b x) (second : HopQueryRun b c y) : HopQueryRun a c (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ first second

private theorem hopQueryUpdate5 (live table answer saved next : List HopQuerySymbol) :
    Function.update (hopQueryTapes live table answer saved) 5 next = hopQueryTapes next table answer saved := by
  funext i
  by_cases equal : i = 5
  · subst i; simp [hopQueryTapes]
  · simp [hopQueryTapes,equal]

private theorem hopQueryUpdate6 (live table answer saved next : List HopQuerySymbol) :
    Function.update (hopQueryTapes live table answer saved) 6 next = hopQueryTapes live next answer saved := by
  funext i
  by_cases equal : i = 6
  · subst i; simp [hopQueryTapes]
  · simp [hopQueryTapes,equal]

private theorem hopQueryUpdate17 (live table answer saved next : List HopQuerySymbol) :
    Function.update (hopQueryTapes live table answer saved) 17 next = hopQueryTapes live table answer next := by
  funext i
  by_cases equal : i = 17
  · subst i; simp [hopQueryTapes]
  · simp [hopQueryTapes,equal]

private theorem hopQueryHeaderStep (second : Bool) (word saved : List HopQuerySymbol) :
    steinerUnaryGraphHopLookupMachine.step
      (hopQueryCfg (some (.header second)) (hopQueryTally::word) [] [] saved) =
      some (hopQueryCfg (some (.header second)) word [] [] (hopQueryTally::saved)) := by
  change some (⟨some (.header second),hopQueryInitial,
    Function.update (Function.update (hopQueryTapes (hopQueryTally::word) [] [] saved) 5 word) 17
      (hopQueryTally::saved)⟩ : steinerUnaryGraphHopLookupMachine.Cfg) = _
  rw [hopQueryUpdate5,hopQueryUpdate17]
  rfl

private theorem hopQueryHeaderLast (second : Bool) (word saved : List HopQuerySymbol) :
    steinerUnaryGraphHopLookupMachine.step
      (hopQueryCfg (some (.header second)) (hopQueryFieldEnd::word) [] [] saved) =
      some (hopQueryCfg (some (hopQueryHeaderNext second)) word [] [] (hopQueryFieldEnd::saved)) := by
  change some (⟨some (hopQueryHeaderNext second),hopQueryInitial,
    Function.update (Function.update (hopQueryTapes (hopQueryFieldEnd::word) [] [] saved) 5 word) 17
      (hopQueryFieldEnd::saved)⟩ : steinerUnaryGraphHopLookupMachine.Cfg) = _
  rw [hopQueryUpdate5,hopQueryUpdate17]
  rfl

private abbrev hopQueryTallies (amount : ℕ) := List.replicate amount hopQueryTally

private def hopQueryHeader (second : Bool) (count : ℕ) (word saved : List HopQuerySymbol) :
    HopQueryRun (hopQueryCfg (some (.header second)) (hopQueryTallies count++hopQueryFieldEnd::word) [] [] saved)
      (hopQueryCfg (some (hopQueryHeaderNext second)) word [] [] (hopQueryFieldEnd::(hopQueryTallies count++saved)))
      (count+1) := by
  induction count generalizing saved with
  | zero => exact hopQueryOne (hopQueryHeaderLast second word saved)
  | succ count ih =>
    have first := hopQueryOne (hopQueryHeaderStep second (hopQueryTallies count++hopQueryFieldEnd::word) saved)
    have all := hopQueryThen first (ih (hopQueryTally::saved))
    have rejoin : hopQueryTallies count++hopQueryTally::saved = hopQueryTallies (count+1)++saved := by
      simp only [hopQueryTallies,List.replicate_succ',List.append_assoc,List.singleton_append]
    rw [rejoin] at all
    simpa only [List.replicate_succ,List.cons_append,Nat.add_comm] using all

private def hopQueryFeed (word saved : List HopQuerySymbol) :
    HopQueryRun (hopQueryCfg (some .feed) [] word [] saved)
      (hopQueryCfg (some hopQueryLookupStart) [] (saved.reverse++word) [] []) (saved.length+1) := by
  induction saved generalizing word with
  | nil =>
    apply hopQueryOne
    change some (⟨some hopQueryLookupStart,hopQueryInitial,
      Function.update (hopQueryTapes [] word [] []) 17 []⟩ : steinerUnaryGraphHopLookupMachine.Cfg) = _
    rw [hopQueryUpdate17]
    rfl
  | cons symbol saved ih =>
    have move : steinerUnaryGraphHopLookupMachine.step (hopQueryCfg (some .feed) [] word [] (symbol::saved)) =
        some (hopQueryCfg (some .feed) [] (symbol::word) [] saved) := by
      change some (⟨some .feed,hopQueryInitial,
        Function.update (Function.update (hopQueryTapes [] word [] (symbol::saved)) 17 saved) 6
          (symbol::word)⟩ : steinerUnaryGraphHopLookupMachine.Cfg) = _
      rw [hopQueryUpdate17,hopQueryUpdate6]
      rfl
    simpa only [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,Nat.add_comm] using
      hopQueryThen (hopQueryOne move) (ih (symbol::word))

private theorem hopQueryUpdate3 (live table answer saved next : List HopQuerySymbol) :
    Function.update (hopQueryTapes live table answer saved) 3 next = hopQueryTapes live table next saved := by
  funext i
  by_cases equal : i = 3
  · subst i; simp [hopQueryTapes]
  · simp [hopQueryTapes,equal]

private theorem hopQueryMountedTapes {k : ℕ} (slots : Fin k ↪ Fin 18)
    (passive : Fin 18 → List HopQuerySymbol) (empty : ∀ i, passive (slots i) = [])
    (port : Fin k) (word : List HopQuerySymbol) (active : Fin k → List HopQuerySymbol)
    (shape : ∀ i, active i = if i = port then word else []) :
    StackIndexEmbedding.tapesAt slots active passive = Function.update passive (slots port) word := by
  funext i
  by_cases mounted : ∃ j, slots j = i
  · obtain ⟨j,rfl⟩ := mounted
    rw [StackIndexEmbedding.tapesAt_image,shape]
    by_cases equal : j = port
    · subst j; simp
    · rw [Function.update_of_ne (slots.injective.ne equal),empty,ite_eq_right equal]
  · have outside : ∀ j, slots j ≠ i := fun j eq => mounted ⟨j,eq⟩
    rw [StackIndexEmbedding.tapesAt_extra _ _ _ outside,Function.update_of_ne (outside port).symm]

private theorem hopQueryTableOutside (saved : List HopQuerySymbol) (i : Fin 17) :
    hopQueryTapes [] [] [] saved (hopQueryTableSlots i) = [] := by
  have below : hopQueryTableSlots i ≠ 17 := by
    intro equal
    have number : i.val = 17 := congrArg Fin.val equal
    omega
  simp [hopQueryTapes,below]

private noncomputable def hopQueryTableMounted (saved : List HopQuerySymbol) (c : HopQueryTable.Cfg) :
    steinerUnaryGraphHopLookupMachine.Cfg :=
  StackIndexEmbedding.configuration hopQueryTableSlots (hopQueryTapes [] [] [] saved)
    (hopQueryTableTag.returningConfiguration .feed c)

private theorem hopQueryTableStep (saved : List HopQuerySymbol) {a b : HopQueryTable.Cfg}
    (move : HopQueryTable.step a = some b) :
    steinerUnaryGraphHopLookupMachine.step (hopQueryTableMounted saved a) = some (hopQueryTableMounted saved b) := by
  have tagged := hopQueryTableTag.step_embedded_return .feed (base := HopQueryTable.m)
    (host := hopQueryTableCode) (fun _ => rfl) move
  have embedded := StackIndexEmbedding.step_on hopQueryTableSlots (base := hopQueryTableCode)
    (hopQueryTapes [] [] [] saved) (hopQueryTableTag.returningConfiguration .feed a)
  rw [tagged] at embedded
  rcases a with ⟨label,r,tapes⟩
  cases label with
  | none => contradiction
  | some _ => exact embedded

private theorem hopQueryTableInit (saved word : List HopQuerySymbol) :
    hopQueryTableMounted saved (initList HopQueryTable word) = hopQueryCfg (some hopQueryTableStart) word [] [] saved := by
  apply congrArg (fun stk : Fin 18 → List HopQuerySymbol =>
    (⟨some hopQueryTableStart,hopQueryInitial,stk⟩ : steinerUnaryGraphHopLookupMachine.Cfg))
  refine (hopQueryMountedTapes hopQueryTableSlots _ (hopQueryTableOutside saved) 5 word _ ?_).trans
    (hopQueryUpdate5 [] [] [] saved word)
  intro i
  change ((initList HopQueryTable word).stk i).map id = _
  rw [List.map_id]
  rfl

private theorem hopQueryTableHalt (saved word : List HopQuerySymbol) :
    hopQueryTableMounted saved (haltList HopQueryTable word) = hopQueryCfg (some .feed) [] word [] saved := by
  apply congrArg (fun stk : Fin 18 → List HopQuerySymbol =>
    (⟨some .feed,hopQueryInitial,stk⟩ : steinerUnaryGraphHopLookupMachine.Cfg))
  refine (hopQueryMountedTapes hopQueryTableSlots _ (hopQueryTableOutside saved) 6 word _ ?_).trans
    (hopQueryUpdate6 [] [] [] saved word)
  intro i
  change ((haltList HopQueryTable word).stk i).map id = _
  rw [List.map_id]
  rfl

private noncomputable def hopQueryRunTable (saved : List HopQuerySymbol)
    {input output : List HopQuerySymbol} {time : ℕ}
    (run : TM2OutputsInTime HopQueryTable input (some output) time) :
    HopQueryRun (hopQueryCfg (some hopQueryTableStart) input [] [] saved)
      (hopQueryCfg (some .feed) [] output [] saved) time := by
  have lifted := iterate_map_some (base := HopQueryTable.step) (hopQueryTableMounted saved)
    (fun move => hopQueryTableStep saved move) run.steps run.evals_in_steps
  change _ = some (hopQueryTableMounted saved (haltList HopQueryTable output)) at lifted
  rw [hopQueryTableInit,hopQueryTableHalt] at lifted
  exact ⟨⟨run.steps,lifted⟩,run.steps_le_m⟩

private noncomputable def hopQueryLookupMounted (c : HopQueryLookup.Cfg) :
    steinerUnaryGraphHopLookupMachine.Cfg :=
  StackIndexEmbedding.configuration hopQueryLookupSlots (hopQueryTapes [] [] [] [])
    (hopQueryLookupTag.configuration c)

private theorem hopQueryLookupStep {a b : HopQueryLookup.Cfg} (move : HopQueryLookup.step a = some b) :
    steinerUnaryGraphHopLookupMachine.step (hopQueryLookupMounted a) = some (hopQueryLookupMounted b) := by
  have tagged := hopQueryLookupTag.step_embedded (base := HopQueryLookup.m) (host := hopQueryLookupCode) (fun _ => rfl) a
  change TM2.step HopQueryLookup.m a = some b at move
  rw [move] at tagged
  change _ = some (hopQueryLookupTag.configuration b) at tagged
  have embedded := StackIndexEmbedding.step_on hopQueryLookupSlots (base := hopQueryLookupCode)
    (hopQueryTapes [] [] [] []) (hopQueryLookupTag.configuration a)
  rw [tagged] at embedded
  rcases a with ⟨label,r,tapes⟩
  cases label with
  | none => contradiction
  | some _ => exact embedded

private theorem hopQueryLookupInit (word : List HopQuerySymbol) :
    hopQueryLookupMounted (initList HopQueryLookup word) = hopQueryCfg (some hopQueryLookupStart) [] word [] [] := by
  apply congrArg (fun stk : Fin 18 → List HopQuerySymbol =>
    (⟨some hopQueryLookupStart,hopQueryInitial,stk⟩ : steinerUnaryGraphHopLookupMachine.Cfg))
  refine (hopQueryMountedTapes hopQueryLookupSlots _ (fun _ => by simp [hopQueryTapes]) 0 word _ ?_).trans
    (hopQueryUpdate6 [] [] [] [] word)
  intro i
  change ((initList HopQueryLookup word).stk i).map id = _
  rw [List.map_id]
  rfl

private theorem hopQueryLookupHalt (word : List HopQuerySymbol) :
    hopQueryLookupMounted (haltList HopQueryLookup word) = hopQueryCfg none [] [] word [] := by
  apply congrArg (fun stk : Fin 18 → List HopQuerySymbol =>
    (⟨none,hopQueryInitial,stk⟩ : steinerUnaryGraphHopLookupMachine.Cfg))
  refine (hopQueryMountedTapes hopQueryLookupSlots _ (fun _ => by simp [hopQueryTapes]) 3 word _ ?_).trans
    (hopQueryUpdate3 [] [] [] [] word)
  intro i
  change ((haltList HopQueryLookup word).stk i).map id = _
  rw [List.map_id]
  rfl

private noncomputable def hopQueryRunLookup {input output : List HopQuerySymbol} {time : ℕ}
    (run : TM2OutputsInTime HopQueryLookup input (some output) time) :
    HopQueryRun (hopQueryCfg (some hopQueryLookupStart) [] input [] []) (hopQueryCfg none [] [] output []) time := by
  have lifted := iterate_map_some (base := HopQueryLookup.step) hopQueryLookupMounted
    (fun move => hopQueryLookupStep move) run.steps run.evals_in_steps
  change _ = some (hopQueryLookupMounted (haltList HopQueryLookup output)) at lifted
  rw [hopQueryLookupInit,hopQueryLookupHalt] at lifted
  exact ⟨⟨run.steps,lifted⟩,run.steps_le_m⟩

private theorem hopQueryInit (word : List HopQuerySymbol) :
    initList steinerUnaryGraphHopLookupMachine word = hopQueryCfg (some (.header false)) word [] [] [] := by
  apply congrArg (fun stk : Fin 18 → List HopQuerySymbol =>
    (⟨some (.header false),hopQueryInitial,stk⟩ : steinerUnaryGraphHopLookupMachine.Cfg))
  funext i
  simp [steinerUnaryGraphHopLookupMachine,hopQueryTapes]

private theorem hopQueryHalt (word : List HopQuerySymbol) :
    haltList steinerUnaryGraphHopLookupMachine word = hopQueryCfg none [] [] word [] := by
  apply congrArg (fun stk : Fin 18 → List HopQuerySymbol =>
    (⟨none,hopQueryInitial,stk⟩ : steinerUnaryGraphHopLookupMachine.Cfg))
  funext i
  by_cases port : i = 3
  · subst i; rfl
  · simp [steinerUnaryGraphHopLookupMachine,hopQueryTapes,port]

/-- The encoded query precedes the original unary graph, which includes
its complete vertex count and any repeated rows. -/
def encodeSteinerUnaryGraphHopLookup {n : ℕ} (rows : List (Fin n × Fin n)) (source target : Fin n) :
    List HopQuerySymbol :=
  encodeSteinerUnaryRoundPriorVector [target.val,source.val]++encodeSteinerUnaryGraphHopCodes rows

private def hopQuerySeparator (r c : ℕ) : List HopQuerySymbol :=
  hopQueryTallies r++hopQueryFieldEnd::(hopQueryTallies c++[hopQueryFieldEnd])

private theorem hopQuerySeparator_exact (r c : ℕ) :
    encodeSteinerUnaryRoundPriorVector [r,c] = hopQuerySeparator r c := by
  simp only [encodeSteinerUnaryRoundPriorVector,hopQuerySeparator,hopQueryTallies,hopQueryTally,hopQueryFieldEnd,
    List.flatMap_cons,List.flatMap_nil,List.append_nil,List.append_assoc,List.singleton_append]

private theorem hopQueryTimeMonotone : Monotone steinerUnaryGraphHopTableTime := by
  intro first last below
  have next : steinerUnaryHopTableTime (3*(first^2+first+1)) ≤ steinerUnaryHopTableTime (3*(last^2+last+1)) := by
    apply steinerUnaryHopTableTime_monotone
    gcongr
  unfold steinerUnaryGraphHopTableTime
  dsimp only
  gcongr

private def hopQueryTablePushBound : ℕ := steinerFinTM2PushBound HopQueryTable

/-- Bound the graph computation and the lookup and copies of their
actual intermediate frames in the original encoded length. -/
def steinerUnaryGraphHopLookupTime (X : ℕ) : ℕ :=
  (1+2*hopQueryTablePushBound)*steinerUnaryGraphHopTableTime X+4*X+5

/-- The original graph and typed demand yield the exact source hop
distance or its unreachable sentinel in one native execution. -/
noncomputable def steinerUnaryGraphHopLookupMachine_run {n : ℕ} (rows : List (Fin n × Fin n))
    (source target : Fin n) :
    let input := encodeSteinerUnaryGraphHopLookup rows source target
    TM2OutputsInTime steinerUnaryGraphHopLookupMachine input
      (some (encodeSteinerUnaryHopLookupResult (some (hops rows.toFinset source target))))
      (steinerUnaryGraphHopLookupTime input.length) := by
  let G := encodeSteinerUnaryGraphHopCodes rows
  let r := target.val
  let c := source.val
  let Q := hopQuerySeparator r c
  let saved := hopQueryFieldEnd::(hopQueryTallies c++hopQueryFieldEnd::hopQueryTallies r)
  let table := steinerUnaryHopTableAnswer rows.toFinset
  let X := (encodeSteinerUnaryGraphHopLookup rows source target).length
  let T := steinerUnaryGraphHopTableTime X
  let Tg := steinerUnaryGraphHopTableTime G.length
  let opt := encodeSteinerUnaryHopLookupResult (some (hops rows.toFinset source target))
  have readTarget := hopQueryHeader false r (hopQueryTallies c++hopQueryFieldEnd::G) []
  have readSource := hopQueryHeader true c G (hopQueryFieldEnd::hopQueryTallies r)
  rw [List.append_nil] at readTarget
  have read := hopQueryThen readTarget readSource
  have tableRun : TM2OutputsInTime HopQueryTable G (some table) Tg := steinerUnaryGraphHopTableMachine_run rows
  have tableStep := hopQueryRunTable saved tableRun
  have feed := hopQueryFeed table saved
  have recoveredHeader : saved.reverse = Q := by
    simp only [saved,Q,hopQuerySeparator,hopQueryTallies,List.reverse_cons,List.reverse_append,List.reverse_replicate,
      List.append_assoc,List.cons_append,List.nil_append]
  have headerLength : saved.length = Q.length := by rw [← recoveredHeader,List.length_reverse]
  rw [recoveredHeader,headerLength] at feed
  have lookup : TM2OutputsInTime HopQueryLookup (Q++table) (some opt) (2*(Q++table).length+4) := by
    have format : encodeSteinerUnaryRoundPriorVector [target.val,source.val] = Q := hopQuerySeparator_exact r c
    simpa only [format] using steinerUnaryHopLookupMachine_graph rows.toFinset source target
  have computed := hopQueryThen (hopQueryThen (hopQueryThen read tableStep) feed) (hopQueryRunLookup lookup)
  change HopQueryRun (initList steinerUnaryGraphHopLookupMachine (encodeSteinerUnaryGraphHopLookup rows source target))
    (haltList steinerUnaryGraphHopLookupMachine opt) (steinerUnaryGraphHopLookupTime X)
  rw [hopQueryInit,hopQueryHalt]
  have input : encodeSteinerUnaryGraphHopLookup rows source target = Q++G := by
    exact congrArg (fun word => word++G) (hopQuerySeparator_exact r c)
  rw [input]
  simp only [Q,hopQuerySeparator,List.append_assoc,List.cons_append]
  refine ⟨computed.toEvalsTo,computed.steps_le_m.trans ?_⟩
  have total : X = Q.length+G.length := by simp only [X,input,List.length_append]
  have graphFits : G.length ≤ X := by omega
  have tableSize := steinerFinTM2OutputLength_le HopQueryTable tableRun
  change table.length ≤ G.length+hopQueryTablePushBound*Tg at tableSize
  have timeFits : Tg ≤ T := hopQueryTimeMonotone graphFits
  have sizeFits := tableSize.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ timeFits) G.length)
  have qLen : Q.length = r+c+2 := by
    simp only [Q,hopQuerySeparator,List.length_append,List.length_replicate,List.length_cons,List.length_nil]
    omega
  calc
    _ ≤ T+4*X+2*(hopQueryTablePushBound*T)+5 := by simp only [List.length_append]; omega
    _ = steinerUnaryGraphHopLookupTime X := by unfold steinerUnaryGraphHopLookupTime; ring

/-- Native graph-to-query time counts the original graph and demand frame. -/
noncomputable def steinerUnaryGraphHopLookupPolynomial : Polynomial ℕ :=
  Polynomial.C (1+2*hopQueryTablePushBound)*steinerUnaryGraphHopTableMachine_polytime.time+
    Polynomial.C 4*Polynomial.X+Polynomial.C 5

theorem steinerUnaryGraphHopLookupPolynomial_eval (X : ℕ) :
    steinerUnaryGraphHopLookupPolynomial.eval X = steinerUnaryGraphHopLookupTime X := by
  simp only [steinerUnaryGraphHopLookupPolynomial,steinerUnaryGraphHopLookupTime,Polynomial.eval_add,Polynomial.eval_mul,
    Polynomial.eval_C,Polynomial.eval_X,steinerUnaryGraphHopTableMachine_polytime,Polynomial.eval_pow,
    Polynomial.eval_comp,steinerUnaryHopTableTime_eval,steinerUnaryGraphHopTableTime]

noncomputable def steinerUnaryGraphHopLookupMachine_polytime :
    TM2ComputableInPolyTime
      (fun input : Σ n : ℕ, List (Fin n × Fin n) × Fin n × Fin n =>
        encodeSteinerUnaryGraphHopLookup input.2.1 input.2.2.1 input.2.2.2)
      id (fun input => encodeSteinerUnaryHopLookupResult (some (hops input.2.1.toFinset input.2.2.1 input.2.2.2))) where
  tm := steinerUnaryGraphHopLookupMachine
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time := steinerUnaryGraphHopLookupPolynomial
  outputsFun input := by
    simpa only [Equiv.refl,List.map_id_fun,id_eq,steinerUnaryGraphHopLookupPolynomial_eval]
      using steinerUnaryGraphHopLookupMachine_run input.2.1 input.2.2.1 input.2.2.2

end OnlineReachabilityPreservers
