import OnlineReachabilityPreservers.SteinerUnarySccCrossingRowMachine

/-! Keep the crossing original/projected arc records in order. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev SccCrossingStreamSymbol := SteinerGraphSeedStartSymbol
private abbrev SccCrossingStreamWord := List SccCrossingStreamSymbol
private abbrev SccCrossingStreamRecord (n : ℕ) := (Fin n × Fin n) × (Fin n × Fin n)
private abbrev SccCrossingStreamChild := steinerUnarySccCrossingRowMachine
private def sccCrossingStreamDivider : SccCrossingStreamSymbol := steinerGraphSeedEarlyDivider

/-- Retain the original records whose projected source and target labels differ. -/
def steinerUnarySccCrossingRecords {n : ℕ} (records : List (SccCrossingStreamRecord n)) :
    List (SccCrossingStreamRecord n) :=
  records.filter (fun row => decide (row.2.1 ≠ row.2.2))

/-- A boundary separates the ordered records from the untouched suffix. -/
def encodeSteinerUnarySccCrossingStream {n : ℕ} (records : List (SccCrossingStreamRecord n))
    (suffix : SccCrossingStreamWord) : SccCrossingStreamWord :=
  encodeSteinerUnarySccProjectionRecords records++sccCrossingStreamDivider::suffix

/-- Every crossing occurrence remains in the original order with both fields. -/
def steinerUnarySccCrossingStreamAnswer {n : ℕ} (records : List (SccCrossingStreamRecord n)) :
    SccCrossingStreamWord :=
  encodeSteinerUnarySccProjectionRecords (steinerUnarySccCrossingRecords records)

/-- Projecting the retained records gives precisely the crossing edges of the condensation. -/
theorem steinerUnarySccCrossingRecords_projected_toFinset {n : ℕ} (graph : List (Fin n × Fin n)) :
    ((steinerUnarySccCrossingRecords (steinerUnarySccProjectionRecords graph graph)).map Prod.snd).toFinset =
      condensation graph.toFinset := by
  ext edge
  simp only [steinerUnarySccCrossingRecords,steinerUnarySccProjectionRecords,List.mem_toFinset,List.mem_map,
    List.mem_filter,decide_eq_true_eq,condensation,Finset.mem_image,Finset.mem_filter]
  constructor
  · rintro ⟨row,⟨⟨original,inGraph,rfl⟩,crosses⟩,rfl⟩
    exact ⟨original,⟨inGraph,crosses⟩,rfl⟩
  · rintro ⟨original,⟨inGraph,crosses⟩,rfl⟩
    exact ⟨(original,projectDemand graph.toFinset original),⟨⟨original,inGraph,rfl⟩,crosses⟩,rfl⟩

private theorem sccCrossingStreamCons {n : ℕ} (row : SccCrossingStreamRecord n)
    (more : List (SccCrossingStreamRecord n)) :
    encodeSteinerUnarySccProjectionRecords (row::more) =
      encodeSteinerUnarySccProjectionRecords [row]++encodeSteinerUnarySccProjectionRecords more := by
  simp only [encodeSteinerUnarySccProjectionRecords,List.flatMap_cons,List.flatMap_nil,List.append_nil]

private theorem sccCrossingStreamAnswerCons {n : ℕ} (row : SccCrossingStreamRecord n)
    (more : List (SccCrossingStreamRecord n)) :
    steinerUnarySccCrossingStreamAnswer (row::more) =
      steinerUnarySccCrossingRowAnswer row++steinerUnarySccCrossingStreamAnswer more := by
  unfold steinerUnarySccCrossingStreamAnswer steinerUnarySccCrossingRecords steinerUnarySccCrossingRowAnswer
  simp only [List.filter_cons,decide_eq_true_eq]
  by_cases crosses : row.2.1 ≠ row.2.2
  · rw [ite_eq_left crosses,ite_eq_left crosses,sccCrossingStreamCons]
  · rw [ite_eq_right crosses,ite_eq_right crosses,List.nil_append]

private theorem sccCrossingStreamSafe {n : ℕ} (row : SccCrossingStreamRecord n) :
    sccCrossingStreamDivider ∉ encodeSteinerUnarySccProjectionRecords [row] := by
  rcases row with ⟨original,projected⟩
  simp only [encodeSteinerUnarySccProjectionRecords,List.flatMap_cons,List.flatMap_nil,List.append_nil]
  intro found
  rcases List.mem_append.mp found with inside | inside
  all_goals
    rcases List.mem_map.mp inside with ⟨code,_,same⟩
    cases same

private theorem sccCrossingStreamRowLength {n : ℕ} (row : SccCrossingStreamRecord n) :
    4 ≤ (encodeSteinerUnarySccProjectionRecords [row]).length := by
  rcases row with ⟨⟨u,v⟩,⟨s,t⟩⟩
  simp only [encodeSteinerUnarySccProjectionRecords,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    encodeSteinerUnaryCutRowStream,List.map_cons,steinerUnaryArcValues,encodeSteinerUnaryArcRows_cons,
    List.length_map,List.length_append,List.length_replicate,List.length_cons]
  omega

private instance : DecidableEq SccCrossingStreamSymbol :=
  inferInstanceAs (DecidableEq (Unit ⊕ (Bool ⊕ (Bool ⊕ Option Bool))))
private instance : Fintype SccCrossingStreamSymbol := SccCrossingStreamChild.Γk₀Fin
private instance : Fintype SccCrossingStreamChild.Λ := SccCrossingStreamChild.ΛFin

private inductive SccCrossingStreamLabel where
  | next
  | row (state : SccCrossingStreamChild.Λ)
  | collect
  | finish
  deriving Fintype

private abbrev SccCrossingStreamRegister := Option SccCrossingStreamSymbol
private abbrev SccCrossingStreamCode :=
  StackMachineTag.Program (Fin 5) SccCrossingStreamSymbol SccCrossingStreamLabel SccCrossingStreamRegister

private def sccCrossingStreamNext (label : SccCrossingStreamLabel) : SccCrossingStreamCode :=
  load (fun _ => none) (goto fun _ => label)

private def sccCrossingStreamSlots : Fin 4 ↪ Fin 5 where
  toFun i := ⟨i.val,i.isLt.trans (by decide)⟩
  inj' := fun _ _ eq => Fin.ext (congrArg (Fin.val : Fin 5 → ℕ) eq)

private def sccCrossingStreamTag : StackMachineTag SccCrossingStreamSymbol SccCrossingStreamSymbol
    SccCrossingStreamChild.Λ SccCrossingStreamLabel SccCrossingStreamChild.σ SccCrossingStreamRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister := id
  readRegister := id
  writeLabel := .row
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def sccCrossingStreamMove (source destination : Fin 5) (apart : source ≠ destination)
    (label : SccCrossingStreamLabel) (after : Option SccCrossingStreamLabel) :
    StackPrefixMove (Fin 5) SccCrossingStreamSymbol SccCrossingStreamLabel SccCrossingStreamRegister where
  source := source
  destination := destination
  apart := apart
  delimiter := none
  insert := []
  again := label
  after := after
  initial := none
  record := id
  read := id
  read_record _ := rfl

private def sccCrossingStreamCollect := sccCrossingStreamMove 1 4 (by decide) .collect (some .next)
private def sccCrossingStreamFinish := sccCrossingStreamMove 4 1 (by decide) .finish none

private def sccCrossingStreamProgram : SccCrossingStreamLabel → SccCrossingStreamCode
  | .next => peek 0 (fun _ => id) <|
      branch (fun seen => decide (seen = some sccCrossingStreamDivider))
        (sccCrossingStreamNext .finish) (sccCrossingStreamNext (.row SccCrossingStreamChild.main))
  | .row state => StackIndexEmbedding.statement sccCrossingStreamSlots
      (sccCrossingStreamTag.returningStatement .collect (SccCrossingStreamChild.m state))
  | .collect => sccCrossingStreamCollect.code
  | .finish => sccCrossingStreamFinish.code

/-- Scan the ordered native arc records and retain exactly the crossings. -/
abbrev steinerUnarySccCrossingStreamMachine : FinTM2 where
  K := Fin 5
  k₀ := 0
  k₁ := 1
  Γ _ := SccCrossingStreamSymbol
  Λ := SccCrossingStreamLabel
  σ := SccCrossingStreamRegister
  main := .next
  initialState := none
  m := sccCrossingStreamProgram

private abbrev SccCrossingStreamHost := steinerUnarySccCrossingStreamMachine
private abbrev SccCrossingStreamTapes := Fin 5 → SccCrossingStreamWord

private def sccCrossingStreamTapes (queue reply reversed : SccCrossingStreamWord) : SccCrossingStreamTapes :=
  ![queue,reply,[],[],reversed]

private def sccCrossingStreamCfg (label : Option SccCrossingStreamLabel) (queue reply reversed : SccCrossingStreamWord) :
    SccCrossingStreamHost.Cfg :=
  ⟨label,none,sccCrossingStreamTapes queue reply reversed⟩

private abbrev SccCrossingStreamRun (first last : SccCrossingStreamHost.Cfg) (ticks : ℕ) :=
  EvalsToInTime SccCrossingStreamHost.step first (some last) ticks

/-- The boundary and suffix are on tape zero, and all crossing records are on tape one. -/
def steinerUnarySccCrossingStreamHalted (following records : SccCrossingStreamWord) :
    steinerUnarySccCrossingStreamMachine.Cfg := sccCrossingStreamCfg none following records []

private def sccCrossingStreamOne {first last : SccCrossingStreamHost.Cfg}
    (step : SccCrossingStreamHost.step first = some last) : SccCrossingStreamRun first last 1 :=
  ⟨⟨1,step⟩,le_rfl⟩

private def sccCrossingStreamThen {first middle last : SccCrossingStreamHost.Cfg} {x y : ℕ}
    (before : SccCrossingStreamRun first middle x) (after : SccCrossingStreamRun middle last y) :
    SccCrossingStreamRun first last (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ before after

private theorem sccCrossingStreamSetReply (queue reply reversed word : SccCrossingStreamWord) :
    Function.update (sccCrossingStreamTapes queue reply reversed) 1 word =
      sccCrossingStreamTapes queue word reversed := by
  funext port
  fin_cases port <;> rfl

private theorem sccCrossingStreamSetReversed (queue reply reversed word : SccCrossingStreamWord) :
    Function.update (sccCrossingStreamTapes queue reply reversed) 4 word =
      sccCrossingStreamTapes queue reply word := by
  funext port
  fin_cases port <;> rfl

private def sccCrossingStreamGate (queue reversed : SccCrossingStreamWord) (finished : Bool)
    (atBoundary : decide (queue.head? = some sccCrossingStreamDivider) = finished) :
    SccCrossingStreamRun (sccCrossingStreamCfg (some .next) queue [] reversed)
      (sccCrossingStreamCfg (some (if finished then .finish else .row SccCrossingStreamChild.main)) queue [] reversed) 1 := by
  apply sccCrossingStreamOne
  change some (TM2.stepAux (sccCrossingStreamProgram .next) none (sccCrossingStreamTapes queue [] reversed)) = _
  simp only [sccCrossingStreamProgram,TM2.stepAux,show sccCrossingStreamTapes queue [] reversed 0 = queue by rfl,
    id_eq,atBoundary]
  cases finished <;> rfl

private def sccCrossingStreamCollectRun (queue reply reversed : SccCrossingStreamWord) :
    SccCrossingStreamRun (sccCrossingStreamCfg (some .collect) queue reply reversed)
      (sccCrossingStreamCfg (some .next) queue [] (reply.reverse++reversed)) (reply.length+1) := by
  let tapes := sccCrossingStreamTapes queue reply reversed
  have run := sccCrossingStreamCollect.runAll (host := sccCrossingStreamProgram) rfl reply tapes rfl rfl
  change SccCrossingStreamRun (sccCrossingStreamCfg (some .collect) queue reply reversed)
    ⟨some .next,none,Function.update (Function.update tapes 4 ([]++reply.reverse++reversed)) 1 []⟩
    (reply.length+1) at run
  simpa only [tapes,List.nil_append,sccCrossingStreamSetReversed,sccCrossingStreamSetReply,sccCrossingStreamCfg] using run

private def sccCrossingStreamFinishRun (queue reversed : SccCrossingStreamWord) :
    SccCrossingStreamRun (sccCrossingStreamCfg (some .finish) queue [] reversed)
      (steinerUnarySccCrossingStreamHalted queue reversed.reverse) (reversed.length+1) := by
  let tapes := sccCrossingStreamTapes queue [] reversed
  have run := sccCrossingStreamFinish.runAll (host := sccCrossingStreamProgram) rfl reversed tapes rfl rfl
  change SccCrossingStreamRun (sccCrossingStreamCfg (some .finish) queue [] reversed)
    ⟨none,none,Function.update (Function.update tapes 1 ([]++reversed.reverse++[])) 4 []⟩
    (reversed.length+1) at run
  simpa only [tapes,List.nil_append,List.append_nil,sccCrossingStreamSetReversed,sccCrossingStreamSetReply,
    steinerUnarySccCrossingStreamHalted,sccCrossingStreamCfg] using run

private theorem sccCrossingStreamMountedTapes (queue reply reversed : SccCrossingStreamWord)
    (source : Fin 4 → SccCrossingStreamWord)
    (shape : ∀ i, source i = if i=0 then queue else if i=1 then reply else []) :
    StackIndexEmbedding.tapesAt sccCrossingStreamSlots (fun i => (source i).map id)
        (sccCrossingStreamTapes [] [] reversed) =
      sccCrossingStreamTapes queue reply reversed := by
  funext port
  by_cases mounted : ∃ i, sccCrossingStreamSlots i = port
  · obtain ⟨i,rfl⟩ := mounted
    rw [StackIndexEmbedding.tapesAt_image,List.map_id,shape]
    fin_cases i <;> rfl
  · have outside : ∀ i, sccCrossingStreamSlots i ≠ port := fun i eq => mounted ⟨i,eq⟩
    have notQueue : port ≠ 0 := (outside 0).symm
    have notReply : port ≠ 1 := (outside 1).symm
    rw [StackIndexEmbedding.tapesAt_extra _ _ _ outside]
    fin_cases port <;> first | rfl | exact (notQueue rfl).elim | exact (notReply rfl).elim

private noncomputable def sccCrossingStreamRunRow {n : ℕ} (row : SccCrossingStreamRecord n)
    (queue reversed : SccCrossingStreamWord) :
    let input := encodeSteinerUnarySccCrossingRow row queue
    let size := (encodeSteinerUnarySccCrossingRow row []).length
    let reply := steinerUnarySccCrossingRowAnswer row
    SccCrossingStreamRun (sccCrossingStreamCfg (some (.row SccCrossingStreamChild.main)) input [] reversed)
      (sccCrossingStreamCfg (some .collect) queue reply reversed) (steinerUnarySccCrossingRowClock.eval size) := by
  intro input size reply
  let extra := sccCrossingStreamTapes [] [] reversed
  let childStart := initList SccCrossingStreamChild input
  let childStop := steinerUnarySccCrossingRowHalted queue reply
  let mount := StackIndexEmbedding.mountedReturn sccCrossingStreamSlots sccCrossingStreamTag .collect extra
  have trace := StackIndexEmbedding.mountedReturn_run sccCrossingStreamSlots sccCrossingStreamTag .collect extra
    (base := SccCrossingStreamChild.m) (host := sccCrossingStreamProgram) (fun _ => rfl)
    (steinerUnarySccCrossingRowMachine_run row queue)
  have entered : mount childStart =
      sccCrossingStreamCfg (some (.row SccCrossingStreamChild.main)) input [] reversed := by
    apply congrArg (fun tapes : SccCrossingStreamTapes =>
      (⟨some (.row SccCrossingStreamChild.main),none,tapes⟩ : SccCrossingStreamHost.Cfg))
    apply sccCrossingStreamMountedTapes
    intro i
    fin_cases i <;> rfl
  have returned : mount childStop = sccCrossingStreamCfg (some .collect) queue reply reversed := by
    apply congrArg (fun tapes : SccCrossingStreamTapes => (⟨some .collect,none,tapes⟩ : SccCrossingStreamHost.Cfg))
    apply sccCrossingStreamMountedTapes
    intro i
    fin_cases i <;> rfl
  change SccCrossingStreamRun (mount childStart) (mount childStop) (steinerUnarySccCrossingRowClock.eval size) at trace
  rw [entered,returned] at trace
  exact trace

private theorem sccCrossingStreamNotBoundary {n : ℕ} (row : SccCrossingStreamRecord n)
    (queue : SccCrossingStreamWord) :
    decide ((encodeSteinerUnarySccCrossingRow row queue).head? = some sccCrossingStreamDivider) = false := by
  apply decide_eq_false
  intro first
  let raw := encodeSteinerUnarySccProjectionRecords [row]
  have size : 4 ≤ raw.length := sccCrossingStreamRowLength row
  have safe : sccCrossingStreamDivider ∉ raw := sccCrossingStreamSafe row
  change (raw++queue).head? = some sccCrossingStreamDivider at first
  cases shape : raw with
  | nil =>
    rw [shape,List.length_nil] at size
    omega
  | cons code rest =>
    rw [shape] at first safe
    have same : code = sccCrossingStreamDivider := Option.some.inj first
    exact safe (same ▸ List.mem_cons_self)

private noncomputable def sccCrossingStreamLoop {n : ℕ} (rows : List (SccCrossingStreamRecord n))
    (suffix reversed : SccCrossingStreamWord) :
    let size := (encodeSteinerUnarySccProjectionRecords rows).length
    SccCrossingStreamRun (sccCrossingStreamCfg (some .next) (encodeSteinerUnarySccCrossingStream rows suffix) [] reversed)
      (steinerUnarySccCrossingStreamHalted (sccCrossingStreamDivider::suffix)
        (reversed.reverse++steinerUnarySccCrossingStreamAnswer rows)) (6*size+reversed.length+2) := by
  intro size
  induction rows generalizing reversed with
  | nil =>
    have advance := sccCrossingStreamGate (sccCrossingStreamDivider::suffix) reversed true rfl
    have run := sccCrossingStreamThen advance (sccCrossingStreamFinishRun (sccCrossingStreamDivider::suffix) reversed)
    change SccCrossingStreamRun (sccCrossingStreamCfg (some .next) (sccCrossingStreamDivider::suffix) [] reversed)
      (steinerUnarySccCrossingStreamHalted (sccCrossingStreamDivider::suffix) (reversed.reverse++[]))
      (0+reversed.length+2)
    simpa only [Nat.zero_add,Nat.add_comm 1,Nat.add_assoc,List.append_nil] using run
  | cons row more induction =>
    let queue := encodeSteinerUnarySccCrossingStream more suffix
    let input := encodeSteinerUnarySccCrossingRow row queue
    let raw := encodeSteinerUnarySccProjectionRecords [row]
    let reply := steinerUnarySccCrossingRowAnswer row
    let accrued := reply.reverse++reversed
    have joined : encodeSteinerUnarySccCrossingStream (row::more) suffix = input := by
      simp only [encodeSteinerUnarySccCrossingStream,input,encodeSteinerUnarySccCrossingRow,queue,
        sccCrossingStreamCons row more,List.append_assoc]
    have gate := sccCrossingStreamGate input reversed false (sccCrossingStreamNotBoundary row queue)
    have classified := sccCrossingStreamRunRow row queue reversed
    have collected := sccCrossingStreamCollectRun queue reply reversed
    have rest := induction accrued
    have ordered : accrued.reverse++steinerUnarySccCrossingStreamAnswer more =
        reversed.reverse++steinerUnarySccCrossingStreamAnswer (row::more) := by
      rw [sccCrossingStreamAnswerCons]
      simp only [accrued,List.reverse_append,List.reverse_reverse,List.append_assoc,reply]
    rw [ordered] at rest
    have run := sccCrossingStreamThen (sccCrossingStreamThen (sccCrossingStreamThen gate classified) collected) rest
    have inputSize : size = raw.length+(encodeSteinerUnarySccProjectionRecords more).length := by
      simp only [size,sccCrossingStreamCons row more,List.length_append,raw]
    have rowSize : (encodeSteinerUnarySccCrossingRow row []).length = raw.length := by
      simp only [encodeSteinerUnarySccCrossingRow,List.append_nil,raw]
    have replySize : reply.length ≤ raw.length := by
      change (if row.2.1 ≠ row.2.2 then raw else []).length ≤ raw.length
      split
      · exact le_rfl
      · exact Nat.zero_le _
    have minRow : 4 ≤ raw.length := sccCrossingStreamRowLength row
    rw [joined]
    refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
    simp only [rowSize,steinerUnarySccCrossingRowClock,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,
      Polynomial.eval_X,accrued,List.length_append,List.length_reverse]
    omega

/-- Each record costs linear work and the kept words make two additional passes. -/
noncomputable def steinerUnarySccCrossingStreamClock : Polynomial ℕ :=
  Polynomial.C 6*Polynomial.X+Polynomial.C 2

/-- Consume the records before the boundary and retain all qualifying records in order. -/
noncomputable def steinerUnarySccCrossingStreamMachine_run {n : ℕ} (records : List (SccCrossingStreamRecord n))
    (suffix : SccCrossingStreamWord) :
    let input := encodeSteinerUnarySccCrossingStream records suffix
    let size := (encodeSteinerUnarySccProjectionRecords records).length
    SccCrossingStreamRun (initList steinerUnarySccCrossingStreamMachine input)
      (steinerUnarySccCrossingStreamHalted (sccCrossingStreamDivider::suffix) (steinerUnarySccCrossingStreamAnswer records))
      (steinerUnarySccCrossingStreamClock.eval size) := by
  intro input size
  have initial : initList SccCrossingStreamHost input = sccCrossingStreamCfg (some .next) input [] [] := by
    apply congrArg (fun tapes : SccCrossingStreamTapes => (⟨some .next,none,tapes⟩ : SccCrossingStreamHost.Cfg))
    funext port
    fin_cases port <;> rfl
  rw [initial]
  simpa only [steinerUnarySccCrossingStreamClock,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,
    Polynomial.eval_X,List.reverse_nil,List.nil_append,List.length_nil,Nat.add_zero] using sccCrossingStreamLoop records suffix []

end OnlineReachabilityPreservers
