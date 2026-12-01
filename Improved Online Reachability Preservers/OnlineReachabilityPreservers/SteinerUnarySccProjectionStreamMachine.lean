import OnlineReachabilityPreservers.SteinerUnarySccPairProjectionMachine

/-! Keep each original directed pair beside its native SCC projection. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev SccStreamSymbol := SteinerGraphSeedStartSymbol
private abbrev SccStreamWord := List SccStreamSymbol
private abbrev SccStreamPair := steinerUnarySccPairProjectionMachine
private def sccStreamDivider : SccStreamSymbol := steinerGraphSeedEarlyDivider
private def sccStreamEnd : SccStreamSymbol := steinerGraphSeedWordSymbol none
private def sccStreamTally : SccStreamSymbol := steinerGraphSeedWordSymbol (some true)
private abbrev sccStreamKey := steinerUnarySccLabelLookupReply

/-- The original directed pairs precede the shared SCC table and opaque suffix. -/
def encodeSteinerUnarySccProjectionStream {n : ℕ} (graph pairs : List (Fin n × Fin n))
    (suffix : SccStreamWord) : SccStreamWord :=
  encodeSteinerUnaryCutRowStream pairs ++ sccStreamDivider ::
    (steinerUnarySccLabelTableAnswer graph ++ sccStreamDivider :: suffix)

/-- Each original source-target pair is retained beside its directed projection. -/
def steinerUnarySccProjectionRecords {n : ℕ} (graph pairs : List (Fin n × Fin n)) :
    List ((Fin n × Fin n) × (Fin n × Fin n)) :=
  pairs.map fun edge => (edge,(componentLabel graph.toFinset edge.1,componentLabel graph.toFinset edge.2))

/-- The projected pair list, paired with the original rows, agrees with the source lift. -/
theorem steinerUnarySccProjectionRecords_source {n : ℕ} (graph pairs : List (Fin n × Fin n)) :
    steinerUnarySccProjectionRecords graph pairs =
      pairs.zip (projectPairsWithChecks (componentLabelTableWithWordWork graph (List.finRange n)).1 pairs).1 := by
  rw [(componentLabelTableWithWordWork_spec graph (List.finRange n) (List.nodup_finRange n) (by simp)).1,
    (projectPairsWithChecks_spec (componentLabel graph.toFinset) (List.finRange n) pairs (by simp)).1]
  induction pairs with
  | nil => rfl
  | cons edge later induction =>
    simpa only [steinerUnarySccProjectionRecords,List.map_cons,List.zip_cons_cons] using
      congrArg (List.cons (edge,(componentLabel graph.toFinset edge.1,componentLabel graph.toFinset edge.2))) induction

/-- Consecutive original and projected rows give an exact native record. -/
def encodeSteinerUnarySccProjectionRecords {n : ℕ} (records : List ((Fin n × Fin n) × (Fin n × Fin n))) :
    SccStreamWord :=
  records.flatMap fun (original,projected) => encodeSteinerUnaryCutRowStream [original]++encodeSteinerUnaryCutRowStream [projected]

/-- Preserve the ordered original pairs and append each pair's directed component labels. -/
def steinerUnarySccProjectionStreamAnswer {n : ℕ} (graph pairs : List (Fin n × Fin n)) : SccStreamWord :=
  encodeSteinerUnarySccProjectionRecords (steinerUnarySccProjectionRecords graph pairs)

private instance : DecidableEq SccStreamSymbol :=
  inferInstanceAs (DecidableEq (Unit ⊕ (Bool ⊕ (Bool ⊕ Option Bool))))
private instance : Fintype SccStreamSymbol := SccStreamPair.Γk₀Fin
private instance : Fintype SccStreamPair.Λ := SccStreamPair.ΛFin
private instance : Fintype SccStreamPair.σ := SccStreamPair.σFin

private inductive SccStreamTransfer where
  | saveQueue | restoreQueue | readSource | readTarget | placeTarget | placeSource
  | keepTarget | keepSource | appendRecord | finish
  deriving DecidableEq

private instance : Fintype SccStreamTransfer where
  elems := {.saveQueue,.restoreQueue,.readSource,.readTarget,.placeTarget,.placeSource,
    .keepTarget,.keepSource,.appendRecord,.finish}
  complete phase := by cases phase <;> decide

private inductive SccStreamLabel where
  | transfer (phase : SccStreamTransfer)
  | next
  | pair (label : SccStreamPair.Λ)
  deriving Fintype

private abbrev SccStreamRegister := Option SccStreamSymbol × SccStreamPair.σ
private abbrev SccStreamCode := StackMachineTag.Program (Fin 12) SccStreamSymbol SccStreamLabel SccStreamRegister
private def sccStreamInitial : SccStreamRegister := (none,SccStreamPair.initialState)
private def sccStreamRecord (seen : Option SccStreamSymbol) : SccStreamRegister := (seen,SccStreamPair.initialState)
private def sccStreamNext (label : SccStreamLabel) : SccStreamCode := load (fun _ => sccStreamInitial) (goto fun _ => label)

private def sccStreamPairSlots : Fin 8 ↪ Fin 12 where
  toFun i := ⟨i.val,i.isLt.trans (by decide)⟩
  inj' := fun _ _ equal => Fin.ext (congrArg (Fin.val : Fin 12 → ℕ) equal)

private def sccStreamPairTag : StackMachineTag SccStreamSymbol SccStreamSymbol SccStreamPair.Λ SccStreamLabel
    SccStreamPair.σ SccStreamRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister r := (none,r)
  readRegister := Prod.snd
  writeLabel := .pair
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def sccStreamMove (source destination : Fin 12) (apart : source ≠ destination)
    (delimiter : Option SccStreamSymbol) (insert : SccStreamWord) (phase : SccStreamTransfer)
    (after : Option SccStreamLabel) :
    StackPrefixMove (Fin 12) SccStreamSymbol SccStreamLabel SccStreamRegister where
  source := source
  destination := destination
  apart := apart
  delimiter := delimiter
  insert := insert
  again := .transfer phase
  after := after
  initial := sccStreamInitial
  record := sccStreamRecord
  read := Prod.fst
  read_record _ := rfl

private def sccStreamPart : SccStreamTransfer → StackPrefixMove (Fin 12) SccStreamSymbol SccStreamLabel SccStreamRegister
  | .saveQueue => sccStreamMove 0 9 (by decide) (some sccStreamDivider) [] .saveQueue (some (.transfer .restoreQueue))
  | .restoreQueue => sccStreamMove 9 8 (by decide) none [] .restoreQueue (some .next)
  | .readSource => sccStreamMove 8 10 (by decide) (some sccStreamEnd) [sccStreamEnd] .readSource (some (.transfer .readTarget))
  | .readTarget => sccStreamMove 8 11 (by decide) (some sccStreamEnd) [sccStreamEnd] .readTarget (some (.transfer .placeTarget))
  | .placeTarget => sccStreamMove 11 0 (by decide) none [] .placeTarget (some (.transfer .placeSource))
  | .placeSource => sccStreamMove 10 0 (by decide) none [] .placeSource (some (.pair SccStreamPair.main))
  | .keepTarget => sccStreamMove 5 1 (by decide) none [] .keepTarget (some (.transfer .keepSource))
  | .keepSource => sccStreamMove 4 1 (by decide) none [] .keepSource (some (.transfer .appendRecord))
  | .appendRecord => sccStreamMove 1 9 (by decide) none [] .appendRecord (some .next)
  | .finish => sccStreamMove 9 1 (by decide) none [] .finish none

private def sccStreamProgram : SccStreamLabel → SccStreamCode
  | .transfer phase => (sccStreamPart phase).code
  | .next => peek 8 (fun _ => sccStreamRecord) <|
      branch (fun r => r.1.isSome) (sccStreamNext (.transfer .readSource)) (sccStreamNext (.transfer .finish))
  | .pair label => StackIndexEmbedding.statement sccStreamPairSlots
      (sccStreamPairTag.returningStatement (.transfer .keepTarget) (SccStreamPair.m label))

/-- Project every original pair using the same native table and retain the original order. -/
abbrev steinerUnarySccProjectionStreamMachine : FinTM2 where
  K := Fin 12
  k₀ := 0
  k₁ := 1
  Γ _ := SccStreamSymbol
  Λ := SccStreamLabel
  σ := SccStreamRegister
  main := .transfer .saveQueue
  initialState := sccStreamInitial
  m := sccStreamProgram

private abbrev SccStreamHost := steinerUnarySccProjectionStreamMachine
private abbrev SccStreamTapes := Fin 12 → SccStreamWord

private structure SccStreamFields where
  table : SccStreamWord := []
  row : SccStreamWord := []
  source : SccStreamWord := []
  target : SccStreamWord := []
  queue : SccStreamWord := []
  reversed : SccStreamWord := []
  sourceKey : SccStreamWord := []
  targetKey : SccStreamWord := []

private def sccStreamTapes (state : SccStreamFields) : SccStreamTapes :=
  ![state.table,state.row,[],[],state.source,state.target,[],[],state.queue,state.reversed,state.sourceKey,state.targetKey]

private def sccStreamCfg (label : Option SccStreamLabel) (state : SccStreamFields) : SccStreamHost.Cfg :=
  ⟨label,sccStreamInitial,sccStreamTapes state⟩

private abbrev SccStreamRun (first last : SccStreamHost.Cfg) (ticks : ℕ) :=
  EvalsToInTime SccStreamHost.step first (some last) ticks

/-- The original table and suffix are on port zero and the ordered projected records are on port one. -/
def steinerUnarySccProjectionStreamHalted (table records : SccStreamWord) : steinerUnarySccProjectionStreamMachine.Cfg :=
  sccStreamCfg none {table:=table,row:=records}

private def sccStreamOne {first last : SccStreamHost.Cfg} (step : SccStreamHost.step first = some last) :
    SccStreamRun first last 1 := ⟨⟨1,step⟩,le_rfl⟩

private def sccStreamThen {first middle last : SccStreamHost.Cfg} {x y : ℕ}
    (before : SccStreamRun first middle x) (after : SccStreamRun middle last y) :
    SccStreamRun first last (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ before after

private theorem sccStreamSetTable (state : SccStreamFields) (word : SccStreamWord) :
    Function.update (sccStreamTapes state) 0 word = sccStreamTapes {state with table:=word} := by
  funext i
  fin_cases i <;> rfl

private theorem sccStreamSetRow (state : SccStreamFields) (word : SccStreamWord) :
    Function.update (sccStreamTapes state) 1 word = sccStreamTapes {state with row:=word} := by
  funext i
  fin_cases i <;> rfl

private theorem sccStreamSetSource (state : SccStreamFields) (word : SccStreamWord) :
    Function.update (sccStreamTapes state) 4 word = sccStreamTapes {state with source:=word} := by
  funext i
  fin_cases i <;> rfl

private theorem sccStreamSetTarget (state : SccStreamFields) (word : SccStreamWord) :
    Function.update (sccStreamTapes state) 5 word = sccStreamTapes {state with target:=word} := by
  funext i
  fin_cases i <;> rfl

private theorem sccStreamSetQueue (state : SccStreamFields) (word : SccStreamWord) :
    Function.update (sccStreamTapes state) 8 word = sccStreamTapes {state with queue:=word} := by
  funext i
  fin_cases i <;> rfl

private theorem sccStreamSetReversed (state : SccStreamFields) (word : SccStreamWord) :
    Function.update (sccStreamTapes state) 9 word = sccStreamTapes {state with reversed:=word} := by
  funext i
  fin_cases i <;> rfl

private theorem sccStreamSetSourceKey (state : SccStreamFields) (word : SccStreamWord) :
    Function.update (sccStreamTapes state) 10 word = sccStreamTapes {state with sourceKey:=word} := by
  funext i
  fin_cases i <;> rfl

private theorem sccStreamSetTargetKey (state : SccStreamFields) (word : SccStreamWord) :
    Function.update (sccStreamTapes state) 11 word = sccStreamTapes {state with targetKey:=word} := by
  funext i
  fin_cases i <;> rfl

private theorem sccStreamPartAgain (phase : SccStreamTransfer) : (sccStreamPart phase).again = .transfer phase := by
  cases phase <;> rfl

private theorem sccStreamPartInitial (phase : SccStreamTransfer) : (sccStreamPart phase).initial = sccStreamInitial := by
  cases phase <;> rfl

private def sccStreamCut (phase : SccStreamTransfer) (mark : SccStreamSymbol) (word tail : SccStreamWord) (tapes : SccStreamTapes)
    (delimiter : (sccStreamPart phase).delimiter = some mark) (shape : tapes (sccStreamPart phase).source = word++mark::tail)
    (safe : mark ∉ word) :
    let part := sccStreamPart phase
    SccStreamRun ⟨some (.transfer phase),sccStreamInitial,tapes⟩
      ⟨part.after,sccStreamInitial,Function.update (Function.update tapes part.destination
        (part.insert++word.reverse++tapes part.destination)) part.source tail⟩ (word.length+1) := by
  intro part
  have instruction : sccStreamProgram part.again = part.code := by rw [sccStreamPartAgain]; rfl
  have accept (data : SccStreamSymbol) (inside : data ∈ word) : part.accept (some data) = true := by
    simp only [StackPrefixMove.accept,show part.delimiter = some mark from delimiter]
    exact decide_eq_true fun equal => safe (Option.some.inj equal ▸ inside)
  have stop : part.accept (mark::tail).head? = false := by
    simp only [StackPrefixMove.accept,show part.delimiter = some mark from delimiter,List.head?_cons,ne_eq,not_true_eq_false,
      decide_false]
  have run := part.run (host := sccStreamProgram) instruction word (mark::tail) tapes shape accept stop
  simp only [part,StackPrefixMove.afterTapes,sccStreamPartAgain,sccStreamPartInitial,List.tail_cons] at run
  exact run

private def sccStreamMoveAll (phase : SccStreamTransfer) (word : SccStreamWord) (tapes : SccStreamTapes)
    (delimiter : (sccStreamPart phase).delimiter = none) (shape : tapes (sccStreamPart phase).source = word) :
    let part := sccStreamPart phase
    SccStreamRun ⟨some (.transfer phase),sccStreamInitial,tapes⟩
      ⟨part.after,sccStreamInitial,Function.update (Function.update tapes part.destination
        (word.reverse++tapes part.destination)) part.source []⟩ (word.length+1) := by
  intro part
  have instruction : sccStreamProgram part.again = part.code := by rw [sccStreamPartAgain]; rfl
  have noInsert : part.insert = [] := by cases phase <;> first | exact rfl | contradiction
  have run := part.runAll (host := sccStreamProgram) instruction word tapes shape delimiter
  simp only [StackPrefixMove.afterTapes,noInsert,List.nil_append,List.tail_nil,part,sccStreamPartAgain,sccStreamPartInitial] at run
  exact run

private theorem sccStreamDividerSafe {n : ℕ} (rows : List (Fin n × Fin n)) :
    sccStreamDivider ∉ encodeSteinerUnaryCutRowStream rows := by
  intro occurs
  rcases List.mem_map.mp occurs with ⟨symbol,_,same⟩
  cases same

private def sccStreamOpenQueue {n : ℕ} (graph pairs : List (Fin n × Fin n)) (suffix : SccStreamWord) :
    let input := encodeSteinerUnarySccProjectionStream graph pairs suffix
    let queue := encodeSteinerUnaryCutRowStream pairs
    let rest := steinerUnarySccLabelTableAnswer graph++sccStreamDivider::suffix
    SccStreamRun (initList SccStreamHost input) (sccStreamCfg (some .next) {table:=rest,queue:=queue}) (2*queue.length+2) := by
  intro input queue rest
  let live := sccStreamTapes {table:=input}
  have cut := sccStreamCut .saveQueue sccStreamDivider queue rest live rfl rfl (sccStreamDividerSafe pairs)
  change SccStreamRun (sccStreamCfg (some (.transfer .saveQueue)) {table:=input})
    (⟨some (.transfer .restoreQueue),sccStreamInitial,Function.update (Function.update live 9 ([]++queue.reverse++[]))
      0 rest⟩ : SccStreamHost.Cfg) (queue.length+1) at cut
  simp only [live,List.nil_append,List.append_nil,sccStreamSetTable,sccStreamSetReversed] at cut
  have restore := sccStreamMoveAll .restoreQueue queue.reverse
    (sccStreamTapes {table:=rest,reversed:=queue.reverse}) rfl rfl
  change SccStreamRun (sccStreamCfg (some (.transfer .restoreQueue)) {table:=rest,reversed:=queue.reverse})
    (⟨some .next,sccStreamInitial,Function.update (Function.update (sccStreamTapes {table:=rest,reversed:=queue.reverse})
      8 (queue.reverse.reverse++[])) 9 []⟩ : SccStreamHost.Cfg) (queue.reverse.length+1) at restore
  simp only [List.reverse_reverse,List.append_nil,List.length_reverse,sccStreamSetQueue,sccStreamSetReversed] at restore
  have begin : sccStreamCfg (some (.transfer .saveQueue)) {table:=input} = initList SccStreamHost input := by
    apply congrArg (fun tape : SccStreamTapes => (⟨some (.transfer .saveQueue),sccStreamInitial,tape⟩ : SccStreamHost.Cfg))
    funext i
    fin_cases i <;> rfl
  rw [begin] at cut
  have run := sccStreamThen cut restore
  have time : queue.length+1+(queue.length+1) = 2*queue.length+2 := by omega
  rw [time] at run
  exact run

private theorem sccStreamKeyShape (rank : ℕ) :
    sccStreamKey rank = List.replicate rank sccStreamTally ++ [sccStreamEnd] := rfl

private theorem sccStreamKeyLength (rank : ℕ) : (sccStreamKey rank).length = rank+1 := by
  simp [sccStreamKeyShape]

private theorem sccStreamKeyAppend (rank : ℕ) (rest : SccStreamWord) :
    sccStreamKey rank++rest = List.replicate rank sccStreamTally++sccStreamEnd::rest := by
  simp only [sccStreamKeyShape,List.append_assoc,List.singleton_append]

private theorem sccStreamKeySafe (rank : ℕ) : sccStreamEnd ∉ List.replicate rank sccStreamTally := by
  intro present
  have separate : sccStreamTally ≠ sccStreamEnd := by decide
  exact separate (List.eq_of_mem_replicate present).symm

private theorem sccStreamPairsCons {n : ℕ} (edge : Fin n × Fin n) (edges : List (Fin n × Fin n)) :
    encodeSteinerUnaryCutRowStream (edge::edges) =
      sccStreamKey edge.1.val++(sccStreamKey edge.2.val++encodeSteinerUnaryCutRowStream edges) := by
  unfold encodeSteinerUnaryCutRowStream
  rw [List.map_cons,show steinerUnaryArcValues edge = (edge.1.val,edge.2.val) from rfl,encodeSteinerUnaryArcRows_cons]
  simp only [sccStreamKeyShape,sccStreamTally,sccStreamEnd,List.append_assoc,List.singleton_append,
    List.map_append,List.map_cons,List.map_replicate]

private def sccStreamPreparePair (left right : ℕ) (table unread reversed : SccStreamWord) :
    let source := sccStreamKey left
    let target := sccStreamKey right
    let state : SccStreamFields := {table:=table,queue:=unread,reversed:=reversed}
    SccStreamRun (sccStreamCfg (some .next) {state with queue:=source++(target++unread)})
      (sccStreamCfg (some (.pair SccStreamPair.main)) {state with table:=source++(target++table)})
      (2*(source.length+target.length)+3) := by
  intro source target state
  let sourceBody := List.replicate left sccStreamTally
  let targetBody := List.replicate right sccStreamTally
  let start := sccStreamTapes {state with queue:=source++(target++unread)}
  have available : (source++(target++unread)).head?.isSome = true := by
    rw [show source++(target++unread) = sourceBody++sccStreamEnd::(target++unread) from sccStreamKeyAppend left _]
    cases left <;> rfl
  have enter : SccStreamRun (sccStreamCfg (some .next) {state with queue:=source++(target++unread)})
      (sccStreamCfg (some (.transfer .readSource)) {state with queue:=source++(target++unread)}) 1 := by
    apply sccStreamOne
    change some (TM2.stepAux (sccStreamProgram .next) sccStreamInitial start) = _
    simp only [sccStreamProgram,TM2.stepAux,show start 8 = source++(target++unread) from rfl,
      sccStreamRecord,available,Bool.cond_true,sccStreamNext]
    rfl
  have first := sccStreamCut .readSource sccStreamEnd sourceBody (target++unread) start rfl
    (sccStreamKeyAppend left (target++unread)) (sccStreamKeySafe left)
  change SccStreamRun (sccStreamCfg (some (.transfer .readSource)) {state with queue:=source++(target++unread)})
    (⟨some (.transfer .readTarget),sccStreamInitial,Function.update (Function.update start 10
      ([sccStreamEnd]++sourceBody.reverse++[])) 8 (target++unread)⟩ : SccStreamHost.Cfg) (sourceBody.length+1) at first
  have leftArchive : source.reverse = [sccStreamEnd]++sourceBody.reverse := by
    simp only [source,sourceBody,sccStreamKeyShape,List.reverse_append,List.reverse_singleton]
  simp only [start,List.append_nil,sccStreamSetSourceKey,sccStreamSetQueue,← leftArchive] at first
  let next := sccStreamTapes {state with queue:=target++unread,sourceKey:=source.reverse}
  have second := sccStreamCut .readTarget sccStreamEnd targetBody unread next rfl (sccStreamKeyAppend right unread)
    (sccStreamKeySafe right)
  change SccStreamRun (sccStreamCfg (some (.transfer .readTarget)) {state with queue:=target++unread,sourceKey:=source.reverse})
    (⟨some (.transfer .placeTarget),sccStreamInitial,Function.update (Function.update next 11
      ([sccStreamEnd]++targetBody.reverse++[])) 8 unread⟩ : SccStreamHost.Cfg) (targetBody.length+1) at second
  have rightArchive : target.reverse = [sccStreamEnd]++targetBody.reverse := by
    simp only [target,targetBody,sccStreamKeyShape,List.reverse_append,List.reverse_singleton]
  simp only [next,List.append_nil,sccStreamSetTargetKey,sccStreamSetQueue,← rightArchive] at second
  let place := sccStreamTapes {state with sourceKey:=source.reverse,targetKey:=target.reverse}
  have putTarget := sccStreamMoveAll .placeTarget target.reverse place rfl rfl
  change SccStreamRun (sccStreamCfg (some (.transfer .placeTarget)) {state with sourceKey:=source.reverse,targetKey:=target.reverse})
    (⟨some (.transfer .placeSource),sccStreamInitial,Function.update (Function.update place 0 (target.reverse.reverse++table)) 11 []⟩ :
      SccStreamHost.Cfg) (target.reverse.length+1) at putTarget
  simp only [place,List.reverse_reverse,List.length_reverse,sccStreamSetTable,sccStreamSetTargetKey] at putTarget
  let last := sccStreamTapes {state with table:=target++table,sourceKey:=source.reverse}
  have putSource := sccStreamMoveAll .placeSource source.reverse last rfl rfl
  change SccStreamRun (sccStreamCfg (some (.transfer .placeSource)) {state with table:=target++table,sourceKey:=source.reverse})
    (⟨some (.pair SccStreamPair.main),sccStreamInitial,Function.update (Function.update last 0
      (source.reverse.reverse++(target++table))) 10 []⟩ : SccStreamHost.Cfg) (source.reverse.length+1) at putSource
  simp only [last,List.reverse_reverse,List.length_reverse,sccStreamSetTable,sccStreamSetSourceKey] at putSource
  have run := sccStreamThen (sccStreamThen (sccStreamThen (sccStreamThen enter first) second) putTarget) putSource
  have ls : sourceBody.length+1 = source.length := by simp [sourceBody,source,sccStreamKeyLength]
  have rs : targetBody.length+1 = target.length := by simp [targetBody,target,sccStreamKeyLength]
  have timing : 1+(sourceBody.length+1)+(targetBody.length+1)+(target.length+1)+(source.length+1) =
      2*(source.length+target.length)+3 := by omega
  rw [timing] at run
  exact run

private theorem sccStreamPairInput {n : ℕ} (graph : List (Fin n × Fin n)) (edge : Fin n × Fin n)
    (suffix : SccStreamWord) :
    encodeSteinerUnarySccPairProjection graph edge suffix =
      sccStreamKey edge.1.val++(sccStreamKey edge.2.val++
        (steinerUnarySccLabelTableAnswer graph++sccStreamDivider::suffix)) := by
  simp only [encodeSteinerUnarySccPairProjection,encodeSteinerUnarySccCanonicalLabelLookup,steinerUnarySccLabelLookupReply,
    List.append_assoc]
  rfl

private theorem sccStreamPairMountedTapes (live row source target unread reversed : SccStreamWord)
    (active : Fin 8 → SccStreamWord)
    (shape : ∀ i, active i = if i=0 then live else if i=1 then row else if i=4 then source else if i=5 then target else []) :
    StackIndexEmbedding.tapesAt sccStreamPairSlots (fun i => (active i).map id)
      (sccStreamTapes {queue:=unread,reversed:=reversed}) =
        sccStreamTapes {table:=live,row:=row,source:=source,target:=target,queue:=unread,reversed:=reversed} := by
  funext port
  by_cases mounted : ∃ i, sccStreamPairSlots i = port
  · obtain ⟨i,rfl⟩ := mounted
    rw [StackIndexEmbedding.tapesAt_image,List.map_id,shape]
    fin_cases i <;> rfl
  · have outside : ∀ i, sccStreamPairSlots i ≠ port := fun i eq => mounted ⟨i,eq⟩
    have p0 : port ≠ 0 := (outside 0).symm
    have p1 : port ≠ 1 := (outside 1).symm
    have p4 : port ≠ 4 := (outside 4).symm
    have p5 : port ≠ 5 := (outside 5).symm
    rw [StackIndexEmbedding.tapesAt_extra _ _ _ outside]
    fin_cases port <;> first | contradiction | rfl

private noncomputable def sccStreamProjectPair {n : ℕ} (graph : List (Fin n × Fin n)) (edge : Fin n × Fin n)
    (unread reversed suffix : SccStreamWord) :
    let input := encodeSteinerUnarySccPairProjection graph edge suffix
    let size := (encodeSteinerUnarySccPairProjection graph edge []).length
    let table := steinerUnarySccLabelTableAnswer graph++sccStreamDivider::suffix
    let row := steinerUnarySccPairProjectionAnswer graph edge
    let source := (sccStreamKey edge.1.val).reverse
    let target := (sccStreamKey edge.2.val).reverse
    SccStreamRun (sccStreamCfg (some (.pair SccStreamPair.main)) {table:=input,queue:=unread,reversed:=reversed})
      (sccStreamCfg (some (.transfer .keepTarget))
        {table:=table,row:=row,source:=source,target:=target,queue:=unread,reversed:=reversed})
      (steinerUnarySccPairProjectionClock.eval size) := by
  intro input size table row source target
  let extra := sccStreamTapes {queue:=unread,reversed:=reversed}
  let after := SccStreamLabel.transfer .keepTarget
  let childStart := initList SccStreamPair input
  let childStop := steinerUnarySccPairProjectionHalted table row source target
  let mount := StackIndexEmbedding.mountedReturn sccStreamPairSlots sccStreamPairTag after extra
  have run := steinerUnarySccPairProjectionMachine_run graph edge suffix
  have lifted := StackIndexEmbedding.mountedReturn_run sccStreamPairSlots sccStreamPairTag after extra
    (base := SccStreamPair.m) (host := sccStreamProgram) (fun _ => rfl) run
  have enter : mount childStart =
      sccStreamCfg (some (.pair SccStreamPair.main)) {table:=input,queue:=unread,reversed:=reversed} := by
    apply congrArg (fun tapes : SccStreamTapes => (⟨some (.pair SccStreamPair.main),sccStreamInitial,tapes⟩ : SccStreamHost.Cfg))
    apply sccStreamPairMountedTapes
    intro i
    fin_cases i <;> rfl
  have leave : mount childStop = sccStreamCfg (some after)
      {table:=table,row:=row,source:=source,target:=target,queue:=unread,reversed:=reversed} := by
    apply congrArg (fun tapes : SccStreamTapes => (⟨some after,sccStreamInitial,tapes⟩ : SccStreamHost.Cfg))
    apply sccStreamPairMountedTapes
    intro i
    fin_cases i <;> rfl
  change EvalsToInTime SccStreamHost.step (mount childStart) (some (mount childStop))
    (steinerUnarySccPairProjectionClock.eval size) at lifted
  rw [enter,leave] at lifted
  exact lifted

private def sccStreamPackRecord (table source target projected unread reversed : SccStreamWord) :
    let word := source++(target++projected)
    let state : SccStreamFields := {table:=table,queue:=unread,reversed:=reversed}
    SccStreamRun (sccStreamCfg (some (.transfer .keepTarget))
      {state with row:=projected,source:=source.reverse,target:=target.reverse})
      (sccStreamCfg (some .next) {state with reversed:=word.reverse++reversed})
      (source.length+target.length+word.length+3) := by
  intro word state
  let first := sccStreamTapes {state with row:=projected,source:=source.reverse,target:=target.reverse}
  have targetMove := sccStreamMoveAll .keepTarget target.reverse first rfl rfl
  change SccStreamRun (sccStreamCfg (some (.transfer .keepTarget))
    {state with row:=projected,source:=source.reverse,target:=target.reverse})
    (⟨some (.transfer .keepSource),sccStreamInitial,Function.update (Function.update first 1
      (target.reverse.reverse++projected)) 5 []⟩ : SccStreamHost.Cfg) (target.reverse.length+1) at targetMove
  simp only [first,List.reverse_reverse,List.length_reverse,sccStreamSetRow,sccStreamSetTarget] at targetMove
  let second := sccStreamTapes {state with row:=target++projected,source:=source.reverse}
  have sourceMove := sccStreamMoveAll .keepSource source.reverse second rfl rfl
  change SccStreamRun (sccStreamCfg (some (.transfer .keepSource)) {state with row:=target++projected,source:=source.reverse})
    (⟨some (.transfer .appendRecord),sccStreamInitial,Function.update (Function.update second 1
      (source.reverse.reverse++(target++projected))) 4 []⟩ : SccStreamHost.Cfg) (source.reverse.length+1) at sourceMove
  simp only [second,List.reverse_reverse,List.length_reverse,sccStreamSetRow,sccStreamSetSource] at sourceMove
  let third := sccStreamTapes {state with row:=word}
  have append := sccStreamMoveAll .appendRecord word third rfl rfl
  change SccStreamRun (sccStreamCfg (some (.transfer .appendRecord)) {state with row:=word})
    (⟨some .next,sccStreamInitial,Function.update (Function.update third 9 (word.reverse++reversed)) 1 []⟩ :
      SccStreamHost.Cfg) (word.length+1) at append
  simp only [third,sccStreamSetReversed,sccStreamSetRow] at append
  have done := sccStreamThen (sccStreamThen targetMove sourceMove) append
  have time : target.length+1+(source.length+1)+(word.length+1) = source.length+target.length+word.length+3 := by omega
  rw [time] at done
  exact done

private theorem sccStreamRecordCons {n : ℕ} (graph : List (Fin n × Fin n)) (edge : Fin n × Fin n) (pairs : List (Fin n × Fin n)) :
    steinerUnarySccProjectionStreamAnswer graph (edge::pairs) =
      (sccStreamKey edge.1.val++(sccStreamKey edge.2.val++steinerUnarySccPairProjectionAnswer graph edge))++
        steinerUnarySccProjectionStreamAnswer graph pairs := by
  simp only [steinerUnarySccProjectionStreamAnswer,steinerUnarySccProjectionRecords,encodeSteinerUnarySccProjectionRecords,
    List.map_cons,List.flatMap_cons]
  rw [sccStreamPairsCons edge []]
  simp only [show encodeSteinerUnaryCutRowStream ([] : List (Fin n × Fin n)) = [] from rfl,List.append_nil,List.append_assoc]
  rfl

private theorem sccStreamPairCount {n : ℕ} (pairs : List (Fin n × Fin n)) : pairs.length ≤ (encodeSteinerUnaryCutRowStream pairs).length := by
  induction pairs with
  | nil => exact Nat.zero_le _
  | cons edge rest smaller =>
    rw [sccStreamPairsCons,List.length_append,List.length_append,List.length_cons,sccStreamKeyLength,sccStreamKeyLength]
    omega

private theorem sccStreamTableCount {n : ℕ} (graph : List (Fin n × Fin n)) :
    n ≤ (steinerUnarySccLabelTableAnswer graph).length := by
  simpa only [steinerUnarySccLabelTableAnswer,List.length_map,List.length_finRange] using
    sccStreamPairCount ((List.finRange n).map fun u => (u,componentLabel graph.toFinset u))

private theorem sccStreamPairFits {n : ℕ} (pairs : List (Fin n × Fin n)) (edge : Fin n × Fin n) (member : edge ∈ pairs) :
    (sccStreamKey edge.1.val).length+(sccStreamKey edge.2.val).length ≤ (encodeSteinerUnaryCutRowStream pairs).length := by
  induction pairs with
  | nil => contradiction
  | cons first rest smaller =>
    rw [sccStreamPairsCons,List.length_append,List.length_append]
    rcases List.mem_cons.mp member with same | inRest
    · subst first; omega
    · have restSize := smaller inRest
      omega

private theorem sccStreamProjectedLength {n : ℕ} (graph : List (Fin n × Fin n)) (edge : Fin n × Fin n) :
    (steinerUnarySccPairProjectionAnswer graph edge).length ≤ 2*n := by
  unfold steinerUnarySccPairProjectionAnswer
  rw [sccStreamPairsCons,List.length_append,List.length_append,sccStreamKeyLength,sccStreamKeyLength]
  have a := (componentLabel graph.toFinset edge.1).isLt
  have b := (componentLabel graph.toFinset edge.2).isLt
  change _ + (_ + 0) ≤ _
  omega

private theorem sccStreamOutputLength {n : ℕ} (graph pairs : List (Fin n × Fin n)) :
    (steinerUnarySccProjectionStreamAnswer graph pairs).length ≤ (encodeSteinerUnaryCutRowStream pairs).length+2*n*pairs.length := by
  induction pairs with
  | nil => exact Nat.zero_le _
  | cons edge rest smaller =>
    rw [sccStreamRecordCons,sccStreamPairsCons]
    simp only [List.length_append,List.length_cons,Nat.mul_succ]
    have row := sccStreamProjectedLength graph edge
    omega

private noncomputable def sccStreamOnePair {n : ℕ} (graph : List (Fin n × Fin n)) (edge : Fin n × Fin n)
    (later : List (Fin n × Fin n)) (suffix reversed : SccStreamWord) (size : ℕ)
    (fits : (encodeSteinerUnarySccPairProjection graph edge []).length ≤ size) :
    let table := steinerUnarySccLabelTableAnswer graph++sccStreamDivider::suffix
    let state : SccStreamFields := {table:=table,queue:=encodeSteinerUnaryCutRowStream later,reversed:=reversed}
    let word := sccStreamKey edge.1.val++(sccStreamKey edge.2.val++steinerUnarySccPairProjectionAnswer graph edge)
    SccStreamRun (sccStreamCfg (some .next) {state with queue:=encodeSteinerUnaryCutRowStream (edge::later)})
      (sccStreamCfg (some .next) {state with reversed:=word.reverse++reversed}) (19*size+24) := by
  intro table state word
  let source := sccStreamKey edge.1.val
  let target := sccStreamKey edge.2.val
  let unread := encodeSteinerUnaryCutRowStream later
  let projected := steinerUnarySccPairProjectionAnswer graph edge
  let querySize := (encodeSteinerUnarySccPairProjection graph edge []).length
  have prepared := sccStreamPreparePair edge.1.val edge.2.val table unread reversed
  have shape : encodeSteinerUnarySccPairProjection graph edge suffix = source++(target++table) :=
    sccStreamPairInput graph edge suffix
  change SccStreamRun (sccStreamCfg (some .next) {state with queue:=source++(target++unread)})
    (sccStreamCfg (some (.pair SccStreamPair.main)) {state with table:=source++(target++table)})
    (2*(source.length+target.length)+3) at prepared
  rw [← shape,← sccStreamPairsCons edge later] at prepared
  have executed := sccStreamProjectPair graph edge unread reversed suffix
  have packed := sccStreamPackRecord table source target projected unread reversed
  have run := sccStreamThen (sccStreamThen prepared executed) packed
  have childSize : querySize = source.length+target.length+(steinerUnarySccLabelTableAnswer graph).length+1 := by
    simp only [querySize,sccStreamPairInput,List.length_append,List.length_cons,List.length_nil,source,target]
    omega
  have queryFits : querySize ≤ size := fits
  have dimension := sccStreamTableCount graph
  have labelLength : projected.length ≤ 2*n := sccStreamProjectedLength graph edge
  have outputLength : word.length = source.length+target.length+projected.length := by
    simp only [word,source,target,projected,List.length_append]
    omega
  change SccStreamRun _ _ (2*(source.length+target.length)+3+
    steinerUnarySccPairProjectionClock.eval querySize+(source.length+target.length+word.length+3)) at run
  refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
  simp only [steinerUnarySccPairProjectionClock,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X]
  omega

set_option maxHeartbeats 1000000 in
private noncomputable def sccStreamLoop {n : ℕ} (graph pairs : List (Fin n × Fin n))
    (suffix reversed : SccStreamWord) (size : ℕ)
    (fits : ∀ edge ∈ pairs, (encodeSteinerUnarySccPairProjection graph edge []).length ≤ size) :
    let table := steinerUnarySccLabelTableAnswer graph++sccStreamDivider::suffix
    SccStreamRun (sccStreamCfg (some .next) {table:=table,queue:=encodeSteinerUnaryCutRowStream pairs,reversed:=reversed})
      (sccStreamCfg (some (.transfer .finish))
        {table:=table,reversed:=(steinerUnarySccProjectionStreamAnswer graph pairs).reverse++reversed})
      (pairs.length*(19*size+24)+1) := by
  induction pairs generalizing reversed with
  | nil =>
    simp only [show encodeSteinerUnaryCutRowStream ([] : List (Fin n × Fin n)) = [] from rfl,
      show steinerUnarySccProjectionStreamAnswer graph [] = [] from rfl,
      List.reverse_nil,List.nil_append,List.length_nil,Nat.zero_mul,Nat.zero_add]
    exact sccStreamOne rfl
  | cons head rest tail =>
    let word := sccStreamKey head.1.val++(sccStreamKey head.2.val++steinerUnarySccPairProjectionAnswer graph head)
    have step := sccStreamOnePair graph head rest suffix reversed size (fits head List.mem_cons_self)
    have later := tail (word.reverse++reversed) (fun edge mem => fits edge (List.mem_cons_of_mem _ mem))
    have all := sccStreamThen step later
    have timing : (19*size+24)+(rest.length*(19*size+24)+1) = (head::rest).length*(19*size+24)+1 := by
      simp only [List.length_cons,Nat.succ_mul]
      omega
    rw [timing] at all
    simpa only [word,sccStreamRecordCons,List.reverse_append,List.append_assoc] using all

private def sccStreamWrite (table output : SccStreamWord) :
    SccStreamRun (sccStreamCfg (some (.transfer .finish)) {table:=table,reversed:=output.reverse})
      (steinerUnarySccProjectionStreamHalted table output) (output.length+1) := by
  let tapes := sccStreamTapes {table:=table,reversed:=output.reverse}
  have move := sccStreamMoveAll .finish output.reverse tapes rfl rfl
  change SccStreamRun (sccStreamCfg (some (.transfer .finish)) {table:=table,reversed:=output.reverse})
    (⟨none,sccStreamInitial,Function.update (Function.update tapes 1 (output.reverse.reverse++[])) 9 []⟩ :
      SccStreamHost.Cfg) (output.reverse.length+1) at move
  simpa only [tapes,List.reverse_reverse,List.append_nil,List.length_reverse,sccStreamSetRow,sccStreamSetReversed,
    steinerUnarySccProjectionStreamHalted,sccStreamCfg] using move

/-- Quadratic transition bound for a shared table and the full original pair stream. -/
noncomputable def steinerUnarySccProjectionStreamClock : Polynomial ℕ :=
  let X : Polynomial ℕ := Polynomial.X
  (Polynomial.C 19*X+Polynomial.C 24)*X+Polynomial.C 2*X^2+Polynomial.C 3*X+Polynomial.C 4

set_option maxHeartbeats 1200000 in
/-- Read the ordered original pairs, project each with the shared canonical
table, and return the original and projected rows in the given order. -/
noncomputable def steinerUnarySccProjectionStreamMachine_run {n : ℕ} (graph pairs : List (Fin n × Fin n))
    (suffix : SccStreamWord) :
    let input := encodeSteinerUnarySccProjectionStream graph pairs suffix
    let size := (encodeSteinerUnarySccProjectionStream graph pairs []).length
    let table := steinerUnarySccLabelTableAnswer graph++sccStreamDivider::suffix
    SccStreamRun (initList steinerUnarySccProjectionStreamMachine input)
      (steinerUnarySccProjectionStreamHalted table (steinerUnarySccProjectionStreamAnswer graph pairs))
      (steinerUnarySccProjectionStreamClock.eval size) := by
  intro input size table
  let queue := encodeSteinerUnaryCutRowStream pairs
  let labels := steinerUnarySccLabelTableAnswer graph
  let output := steinerUnarySccProjectionStreamAnswer graph pairs
  have sizeShape : size = queue.length+labels.length+2 := by
    simp only [size,encodeSteinerUnarySccProjectionStream,List.length_append,List.length_cons,List.length_nil,queue,labels]
    omega
  have fits (edge : Fin n × Fin n) (member : edge ∈ pairs) :
      (encodeSteinerUnarySccPairProjection graph edge []).length ≤ size := by
    have raw : (sccStreamKey edge.1.val).length+(sccStreamKey edge.2.val).length ≤ queue.length :=
      sccStreamPairFits pairs edge member
    simp only [sccStreamPairInput,List.length_append,List.length_cons,List.length_nil,Nat.zero_add]
    change (sccStreamKey edge.1.val).length+((sccStreamKey edge.2.val).length+(labels.length+1)) ≤ size
    omega
  have opened := sccStreamOpenQueue graph pairs suffix
  have looped := sccStreamLoop graph pairs suffix [] size fits
  simp only [List.append_nil] at looped
  have finish := sccStreamWrite table output
  have all := sccStreamThen (sccStreamThen opened looped) finish
  have count : pairs.length ≤ queue.length := sccStreamPairCount pairs
  have vertexCount : n ≤ labels.length := sccStreamTableCount graph
  have work : pairs.length*(19*size+24) ≤ (19*size+24)*size :=
    (Nat.mul_le_mul_right _ (show pairs.length ≤ size by omega)).trans_eq (Nat.mul_comm _ _)
  have both : n*pairs.length ≤ size^2 := by
    rw [pow_two]
    exact Nat.mul_le_mul (by omega) (by omega)
  have length : output.length ≤ queue.length+2*size^2 := by
    have base := sccStreamOutputLength graph pairs
    change output.length ≤ queue.length+2*n*pairs.length at base
    rw [Nat.mul_assoc] at base
    omega
  change SccStreamRun _ _ (2*queue.length+2+(pairs.length*(19*size+24)+1)+(output.length+1)) at all
  refine ⟨all.toEvalsTo,all.steps_le_m.trans ?_⟩
  simp only [steinerUnarySccProjectionStreamClock,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_X,
    Polynomial.eval_pow,Polynomial.eval_C]
  omega

end OnlineReachabilityPreservers
