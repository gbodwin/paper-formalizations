import OnlineReachabilityPreservers.SteinerUnarySccLiftArchiveQueryMachine
import OnlineReachabilityPreservers.SteinerUnarySccLiftChoices

/-! Lift the next selected quotient arc and append its original representative to the output. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev SccLiftQueryStepArc (n : ℕ) := Fin n × Fin n
private abbrev SccLiftQueryStepRecord (n : ℕ) := SccLiftQueryStepArc n × SccLiftQueryStepArc n
private abbrev SccLiftQueryStepSymbol := SteinerGraphSeedStartSymbol
private abbrev SccLiftQueryStepWord := List SccLiftQueryStepSymbol
private abbrev SccLiftQueryStepChild := steinerUnarySccLiftArchiveQueryMachine
private def sccLiftQueryStepTally : SccLiftQueryStepSymbol := steinerGraphSeedWordSymbol (some true)
private def sccLiftQueryStepEnd : SccLiftQueryStepSymbol := steinerGraphSeedWordSymbol none
private def sccLiftQueryStepKey (rank : ℕ) : SccLiftQueryStepWord :=
  List.replicate rank sccLiftQueryStepTally++[sccLiftQueryStepEnd]

private instance : DecidableEq SccLiftQueryStepSymbol :=
  inferInstanceAs (DecidableEq (Unit ⊕ (Bool ⊕ (Bool ⊕ Option Bool))))
private instance : Fintype SccLiftQueryStepSymbol := SccLiftQueryStepChild.Γk₀Fin
private instance : Fintype SccLiftQueryStepChild.Λ := SccLiftQueryStepChild.ΛFin
private instance : Fintype SccLiftQueryStepChild.σ := SccLiftQueryStepChild.σFin

private inductive SccLiftQueryStepLabel where
  | capture (target : Bool)
  | query (state : SccLiftQueryStepChild.Λ)
  | append (commitRow : Bool)
  | clearQuery
  | finish
  deriving Fintype

private abbrev SccLiftQueryStepRegister := Option SccLiftQueryStepSymbol × SccLiftQueryStepChild.σ
private abbrev SccLiftQueryStepCode :=
  StackMachineTag.Program (Fin 20) SccLiftQueryStepSymbol SccLiftQueryStepLabel SccLiftQueryStepRegister
private def sccLiftQueryStepInitial : SccLiftQueryStepRegister := (none,SccLiftQueryStepChild.initialState)
private def sccLiftQueryStepRecordSymbol (seen : Option SccLiftQueryStepSymbol) : SccLiftQueryStepRegister :=
  (seen,SccLiftQueryStepChild.initialState)

private def sccLiftQueryStepCapture (target : Bool) :
    StackPrefixMove (Fin 20) SccLiftQueryStepSymbol SccLiftQueryStepLabel SccLiftQueryStepRegister where
  source := 18
  destination := 1
  apart := by decide
  delimiter := some sccLiftQueryStepEnd
  insert := [sccLiftQueryStepEnd]
  again := .capture target
  after := some (if target then .query SccLiftQueryStepChild.main else .capture true)
  initial := sccLiftQueryStepInitial
  record := sccLiftQueryStepRecordSymbol
  read := Prod.fst
  read_record _ := rfl

private def sccLiftQueryStepAppend (commitRow : Bool) :
    StackPrefixMove (Fin 20) SccLiftQueryStepSymbol SccLiftQueryStepLabel SccLiftQueryStepRegister where
  source := if commitRow then 2 else 16
  destination := if commitRow then 19 else 2
  apart := by cases commitRow <;> decide
  delimiter := none
  insert := []
  again := .append commitRow
  after := some (if commitRow then .clearQuery else .append true)
  initial := sccLiftQueryStepInitial
  record := sccLiftQueryStepRecordSymbol
  read := Prod.fst
  read_record _ := rfl

private def sccLiftQueryStepChildSlots : Fin 18 ↪ Fin 20 where
  toFun i := ⟨i.val,i.isLt.trans (by decide)⟩
  inj' := fun _ _ same => Fin.ext (congrArg (Fin.val : Fin 20 → ℕ) same)
private def sccLiftQueryStepChildTag : StackMachineTag SccLiftQueryStepSymbol SccLiftQueryStepSymbol
    SccLiftQueryStepChild.Λ SccLiftQueryStepLabel SccLiftQueryStepChild.σ SccLiftQueryStepRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister r := (none,r)
  readRegister := Prod.snd
  writeLabel := .query
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def sccLiftQueryStepClear : StackTapeDrain (Fin 1) SccLiftQueryStepSymbol Unit SccLiftQueryStepRegister where
  ports := List.finRange 1
  complete i := List.mem_finRange i
  output := 0
  mark := steinerGraphSeedEarlyDivider
  again := ()
  initial := sccLiftQueryStepInitial
  record := sccLiftQueryStepRecordSymbol
  read := Prod.fst
  read_record _ := rfl
private def sccLiftQueryStepClearSlot : Fin 1 ↪ Fin 20 where
  toFun _ := 1
  inj' := fun _ _ _ => Subsingleton.elim _ _
private def sccLiftQueryStepClearTag : StackMachineTag SccLiftQueryStepSymbol SccLiftQueryStepSymbol
    Unit SccLiftQueryStepLabel SccLiftQueryStepRegister SccLiftQueryStepRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister := id
  readRegister := id
  writeLabel := fun _ => .clearQuery
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def sccLiftQueryStepProgram : SccLiftQueryStepLabel → SccLiftQueryStepCode
  | .capture target => (sccLiftQueryStepCapture target).code
  | .query state => StackIndexEmbedding.statement sccLiftQueryStepChildSlots <|
      sccLiftQueryStepChildTag.returningStatement (.append false) (SccLiftQueryStepChild.m state)
  | .append commitRow => (sccLiftQueryStepAppend commitRow).code
  | .clearQuery => StackIndexEmbedding.statement sccLiftQueryStepClearSlot <|
      sccLiftQueryStepClearTag.returningStatement .finish sccLiftQueryStepClear.code
  | .finish => pop 1 (fun _ _ => sccLiftQueryStepInitial) halt

/-- Lift the first selected quotient row with the verified archive query. -/
abbrev steinerUnarySccLiftQueryStepMachine : FinTM2 where
  K := Fin 20
  k₀ := 18
  k₁ := 19
  Γ _ := SccLiftQueryStepSymbol
  Λ := SccLiftQueryStepLabel
  σ := SccLiftQueryStepRegister
  main := .capture false
  initialState := sccLiftQueryStepInitial
  m := sccLiftQueryStepProgram

private abbrev SccLiftQueryStepHost := steinerUnarySccLiftQueryStepMachine
private abbrev SccLiftQueryStepTapes := Fin 20 → SccLiftQueryStepWord
private structure SccLiftQueryStepFields where
  queue : SccLiftQueryStepWord := []
  output : SccLiftQueryStepWord := []
  archive : SccLiftQueryStepWord := []
  query : SccLiftQueryStepWord := []
  reply : SccLiftQueryStepWord := []
  scratch : SccLiftQueryStepWord := []

private def sccLiftQueryStepTapes (f : SccLiftQueryStepFields) : SccLiftQueryStepTapes :=
  fun port => if port=1 then f.query else if port=2 then f.scratch else if port=16 then f.reply
    else if port=17 then f.archive else if port=18 then f.queue else if port=19 then f.output else []
private def sccLiftQueryStepCfg (label : Option SccLiftQueryStepLabel) (f : SccLiftQueryStepFields) :
    SccLiftQueryStepHost.Cfg :=
  ⟨label,sccLiftQueryStepInitial,sccLiftQueryStepTapes f⟩
private abbrev SccLiftQueryStepRun (first last : SccLiftQueryStepHost.Cfg) (ticks : ℕ) :=
  EvalsToInTime SccLiftQueryStepHost.step first (some last) ticks

/-- The complete archive is on tape seventeen, the selected queue on eighteen, and the previous output on nineteen. -/
def steinerUnarySccLiftQueryStepStart (archive queue output : SccLiftQueryStepWord) :
    steinerUnarySccLiftQueryStepMachine.Cfg :=
  sccLiftQueryStepCfg (some (.capture false)) {archive,queue,output}

/-- Preserve the archive and unread selected rows and return the extended reversed output. -/
def steinerUnarySccLiftQueryStepHalted (archive queue output : SccLiftQueryStepWord) :
    steinerUnarySccLiftQueryStepMachine.Cfg :=
  sccLiftQueryStepCfg none {archive,queue,output}

/-- A complete directed quotient row precedes the unopened query stream. -/
def encodeSteinerUnarySccLiftQueryStep {n : ℕ} (key : SccLiftQueryStepArc n) (suffix : SccLiftQueryStepWord) :
    SccLiftQueryStepWord := encodeSteinerUnaryCutRowStream [key]++suffix

private theorem sccLiftQueryStepRow_shape {n : ℕ} (key : SccLiftQueryStepArc n) :
    encodeSteinerUnaryCutRowStream [key] = sccLiftQueryStepKey key.1.val++sccLiftQueryStepKey key.2.val := by
  simp only [encodeSteinerUnaryCutRowStream,List.map_cons,steinerUnaryArcValues,encodeSteinerUnaryArcRows_cons,
    show encodeSteinerUnaryArcRows [] = [] by rfl,List.map_append,List.map_replicate,List.map_nil,
    sccLiftQueryStepKey,sccLiftQueryStepTally,sccLiftQueryStepEnd,List.append_assoc,List.cons_append,List.nil_append]

/-- No complete unary query row begins with the enclosing queue divider. -/
theorem steinerUnarySccLiftQueryStep_head {n : ℕ} (key : SccLiftQueryStepArc n) (suffix : SccLiftQueryStepWord) :
    decide ((encodeSteinerUnarySccLiftQueryStep key suffix).head? = some steinerGraphSeedEarlyDivider) = false := by
  simp only [encodeSteinerUnarySccLiftQueryStep,sccLiftQueryStepRow_shape,List.append_assoc]
  generalize key.1.val = rank
  cases rank <;> rfl

/-- At least the two field boundaries occur in a complete unary query row. -/
theorem steinerUnarySccLiftQueryStep_length {n : ℕ} (key : SccLiftQueryStepArc n) :
    2 ≤ (encodeSteinerUnaryCutRowStream [key]).length := by
  simp only [sccLiftQueryStepRow_shape,sccLiftQueryStepKey,List.length_append,List.length_replicate,
    List.length_cons,List.length_nil]
  omega

private def sccLiftQueryStepThen {first middle last : SccLiftQueryStepHost.Cfg} {x y : ℕ}
    (before : SccLiftQueryStepRun first middle x) (after : SccLiftQueryStepRun middle last y) :
    SccLiftQueryStepRun first last (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ before after

private theorem sccLiftQueryStepSetQuery (f : SccLiftQueryStepFields) (word : SccLiftQueryStepWord) :
    Function.update (sccLiftQueryStepTapes f) 1 word = sccLiftQueryStepTapes {f with query := word} := by
  funext port
  by_cases atQuery : port=1
  · subst port
    rfl
  · simp [sccLiftQueryStepTapes,atQuery]

private theorem sccLiftQueryStepSetQueue (f : SccLiftQueryStepFields) (word : SccLiftQueryStepWord) :
    Function.update (sccLiftQueryStepTapes f) 18 word = sccLiftQueryStepTapes {f with queue := word} := by
  funext port
  by_cases atQueue : port=18
  · subst port
    rfl
  · simp [sccLiftQueryStepTapes,atQueue]

private theorem sccLiftQueryStepSetScratch (f : SccLiftQueryStepFields) (word : SccLiftQueryStepWord) :
    Function.update (sccLiftQueryStepTapes f) 2 word = sccLiftQueryStepTapes {f with scratch := word} := by
  funext port
  by_cases atScratch : port=2
  · subst port
    rfl
  · simp [sccLiftQueryStepTapes,atScratch]

private theorem sccLiftQueryStepSetReply (f : SccLiftQueryStepFields) (word : SccLiftQueryStepWord) :
    Function.update (sccLiftQueryStepTapes f) 16 word = sccLiftQueryStepTapes {f with reply := word} := by
  funext port
  by_cases atReply : port=16
  · subst port
    rfl
  · simp [sccLiftQueryStepTapes,atReply]

private theorem sccLiftQueryStepSetOutput (f : SccLiftQueryStepFields) (word : SccLiftQueryStepWord) :
    Function.update (sccLiftQueryStepTapes f) 19 word = sccLiftQueryStepTapes {f with output := word} := by
  funext port
  by_cases atOutput : port=19
  · subst port
    rfl
  · simp [sccLiftQueryStepTapes,atOutput]

private def sccLiftQueryStepCaptureRun (target : Bool) (rank : ℕ) (suffix saved archive output : SccLiftQueryStepWord) :
    let tape := sccLiftQueryStepKey rank++suffix
    SccLiftQueryStepRun (sccLiftQueryStepCfg (some (.capture target)) {queue := tape,archive,output,query := saved})
      (sccLiftQueryStepCfg (sccLiftQueryStepCapture target).after
        {queue := suffix,archive,output,query := (sccLiftQueryStepKey rank).reverse++saved}) (rank+1) := by
  intro tape
  let f : SccLiftQueryStepFields := {queue := tape,archive,output,query := saved}
  let tapes := sccLiftQueryStepTapes f
  let part := sccLiftQueryStepCapture target
  have source : tapes part.source = List.replicate rank sccLiftQueryStepTally++sccLiftQueryStepEnd::suffix := by
    change (List.replicate rank sccLiftQueryStepTally++[sccLiftQueryStepEnd])++suffix = _
    simp only [List.append_assoc,List.singleton_append]
  have moved := part.runUnary (host := sccLiftQueryStepProgram) rfl sccLiftQueryStepTally rank
    (sccLiftQueryStepEnd::suffix) tapes source rfl rfl
  change SccLiftQueryStepRun (sccLiftQueryStepCfg (some (.capture target)) f)
    ⟨part.after,sccLiftQueryStepInitial,
      Function.update (Function.update tapes 1 ([sccLiftQueryStepEnd]++(List.replicate rank sccLiftQueryStepTally).reverse++saved))
        18 suffix⟩ (rank+1) at moved
  simp only [tapes,sccLiftQueryStepSetQuery,sccLiftQueryStepSetQueue] at moved
  have reversed : (sccLiftQueryStepKey rank).reverse = [sccLiftQueryStepEnd]++(List.replicate rank sccLiftQueryStepTally).reverse := by
    simp only [sccLiftQueryStepKey,List.reverse_append,List.reverse_singleton]
  rw [reversed]
  exact moved

private def sccLiftQueryStepReadRun {n : ℕ} (key : SccLiftQueryStepArc n) (suffix archive output : SccLiftQueryStepWord) :
    let input := encodeSteinerUnarySccLiftQueryStep key suffix
    let query := (encodeSteinerUnaryCutRowStream [key]).reverse
    SccLiftQueryStepRun (steinerUnarySccLiftQueryStepStart archive input output)
      (sccLiftQueryStepCfg (some (.query SccLiftQueryStepChild.main)) {queue := suffix,archive,output,query})
      query.length := by
  intro input query
  let source := sccLiftQueryStepKey key.1.val
  let target := sccLiftQueryStepKey key.2.val
  have first := sccLiftQueryStepCaptureRun false key.1.val (target++suffix) [] archive output
  have second := sccLiftQueryStepCaptureRun true key.2.val suffix source.reverse archive output
  simp only [List.append_nil] at first
  have run := sccLiftQueryStepThen first second
  have parse : input = source++(target++suffix) := by
    simp only [input,encodeSteinerUnarySccLiftQueryStep,sccLiftQueryStepRow_shape,source,target,List.append_assoc]
  have saved : target.reverse++source.reverse = query := by
    simp only [query,sccLiftQueryStepRow_shape,source,target,List.reverse_append]
  change SccLiftQueryStepRun (steinerUnarySccLiftQueryStepStart archive (source++(target++suffix)) output)
    (sccLiftQueryStepCfg (some (.query SccLiftQueryStepChild.main)) {queue := suffix,archive,output,query := target.reverse++source.reverse})
    (key.1.val+1+(key.2.val+1)) at run
  rw [← parse,saved] at run
  refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
  simp only [query,sccLiftQueryStepRow_shape,sccLiftQueryStepKey,List.length_reverse,List.length_append,
    List.length_replicate,List.length_cons,List.length_nil]
  omega

private theorem sccLiftQueryStepMounted (f : SccLiftQueryStepFields) (live : Fin 18 → SccLiftQueryStepWord)
    (shape : ∀ i, live i = sccLiftQueryStepTapes f (sccLiftQueryStepChildSlots i)) :
    StackIndexEmbedding.tapesAt sccLiftQueryStepChildSlots (fun i => (live i).map id)
      (sccLiftQueryStepTapes {queue := f.queue,output := f.output}) = sccLiftQueryStepTapes f := by
  funext port
  by_cases mounted : ∃ i, sccLiftQueryStepChildSlots i = port
  · obtain ⟨i,rfl⟩ := mounted
    rw [StackIndexEmbedding.tapesAt_image,List.map_id,shape]
  · have outside (i : Fin 18) : sccLiftQueryStepChildSlots i ≠ port := fun same => mounted ⟨i,same⟩
    have queryFree : port ≠ 1 := (outside 1).symm
    have scratchFree : port ≠ 2 := (outside 2).symm
    have replyFree : port ≠ 16 := (outside 16).symm
    have archiveFree : port ≠ 17 := (outside 17).symm
    rw [StackIndexEmbedding.tapesAt_extra _ _ _ outside]
    simp only [sccLiftQueryStepTapes,queryFree,scratchFree,replyFree,archiveFree,ite_false]

private noncomputable def sccLiftQueryStepFindRun {n : ℕ} (records : List (SccLiftQueryStepRecord n))
    (key : SccLiftQueryStepArc n) (queue output : SccLiftQueryStepWord) :
    let archive := encodeSteinerUnarySccLiftArchive records
    let query := (encodeSteinerUnaryCutRowStream [key]).reverse
    let reply := encodeSteinerUnarySccLiftBest (steinerUnarySccLiftRepresentative key records)
    SccLiftQueryStepRun (sccLiftQueryStepCfg (some (.query SccLiftQueryStepChild.main)) {queue,output,archive,query})
      (sccLiftQueryStepCfg (some (.append false)) {queue,output,archive,query,reply})
      (steinerUnarySccLiftArchiveQueryClock.eval (archive.length+query.length)) := by
  intro archive query reply
  let extra := sccLiftQueryStepTapes {queue,output}
  let mount := StackIndexEmbedding.mountedReturn sccLiftQueryStepChildSlots sccLiftQueryStepChildTag (.append false) extra
  let first := steinerUnarySccLiftArchiveQueryStart query archive
  let last := steinerUnarySccLiftArchiveQueryHalted query reply archive
  have native := StackIndexEmbedding.mountedReturn_run sccLiftQueryStepChildSlots sccLiftQueryStepChildTag (.append false)
    extra (base := SccLiftQueryStepChild.m) (host := sccLiftQueryStepProgram) (fun _ => rfl)
    (steinerUnarySccLiftArchiveQueryMachine_run records key)
  have entered : mount first = sccLiftQueryStepCfg (some (.query SccLiftQueryStepChild.main)) {queue,output,archive,query} := by
    apply congrArg (fun tapes : SccLiftQueryStepTapes =>
      (⟨some (.query SccLiftQueryStepChild.main),sccLiftQueryStepInitial,tapes⟩ : SccLiftQueryStepHost.Cfg))
    apply sccLiftQueryStepMounted {queue,output,archive,query} first.stk
    intro i
    fin_cases i <;> rfl
  have returned : mount last = sccLiftQueryStepCfg (some (.append false)) {queue,output,archive,query,reply} := by
    apply congrArg (fun tapes : SccLiftQueryStepTapes =>
      (⟨some (.append false),sccLiftQueryStepInitial,tapes⟩ : SccLiftQueryStepHost.Cfg))
    apply sccLiftQueryStepMounted {queue,output,archive,query,reply} last.stk
    intro i
    fin_cases i <;> rfl
  change SccLiftQueryStepRun (mount first) (mount last)
    (steinerUnarySccLiftArchiveQueryClock.eval (archive.length+query.length)) at native
  rw [entered,returned] at native
  exact native

private def sccLiftQueryStepAppendRun (queue output archive query reply : SccLiftQueryStepWord) :
    SccLiftQueryStepRun (sccLiftQueryStepCfg (some (.append false)) {queue,output,archive,query,reply})
      (sccLiftQueryStepCfg (some .clearQuery) {queue,output := reply++output,archive,query})
      (2*reply.length+2) := by
  let before : SccLiftQueryStepFields := {queue,output,archive,query,reply}
  let initial := sccLiftQueryStepTapes before
  have move := (sccLiftQueryStepAppend false).runAll (host := sccLiftQueryStepProgram)
    rfl reply initial rfl rfl
  change SccLiftQueryStepRun (sccLiftQueryStepCfg (some (.append false)) before)
    ⟨some (.append true),sccLiftQueryStepInitial,
      Function.update (Function.update initial 2 (reply.reverse++[])) 16 []⟩ (reply.length+1) at move
  simp only [initial,List.append_nil,sccLiftQueryStepSetScratch,sccLiftQueryStepSetReply] at move
  let after : SccLiftQueryStepFields := {queue,output,archive,query,scratch := reply.reverse}
  let moved := sccLiftQueryStepTapes after
  have append := (sccLiftQueryStepAppend true).runAll (host := sccLiftQueryStepProgram)
    rfl reply.reverse moved rfl rfl
  change SccLiftQueryStepRun (sccLiftQueryStepCfg (some (.append true)) after)
    ⟨some .clearQuery,sccLiftQueryStepInitial,
      Function.update (Function.update moved 19 (reply.reverse.reverse++output)) 2 []⟩ (reply.reverse.length+1) at append
  simp only [moved,List.reverse_reverse,List.length_reverse,sccLiftQueryStepSetOutput,sccLiftQueryStepSetScratch] at append
  have run := sccLiftQueryStepThen move append
  exact ⟨run.toEvalsTo,run.steps_le_m.trans (by omega)⟩

private noncomputable def sccLiftQueryStepClearRun (queue output archive query : SccLiftQueryStepWord) :
    SccLiftQueryStepRun (sccLiftQueryStepCfg (some .clearQuery) {queue,output,archive,query})
      (steinerUnarySccLiftQueryStepHalted archive queue output) (query.length+2) := by
  let base : SccLiftQueryStepFields := {queue,output,archive}
  let extra := sccLiftQueryStepTapes base
  let active : Fin 1 → SccLiftQueryStepWord := fun _ => query
  let mark := [steinerGraphSeedEarlyDivider]
  let first : TM2.Cfg (fun _ : Fin 1 => SccLiftQueryStepSymbol) Unit SccLiftQueryStepRegister :=
    ⟨some (),sccLiftQueryStepInitial,active⟩
  let last : TM2.Cfg (fun _ : Fin 1 => SccLiftQueryStepSymbol) Unit SccLiftQueryStepRegister :=
    ⟨none,sccLiftQueryStepInitial,Function.update (fun _ => []) 0 mark⟩
  let mount := StackIndexEmbedding.mountedReturn sccLiftQueryStepClearSlot sccLiftQueryStepClearTag .finish extra
  have erased := StackIndexEmbedding.mountedReturn_run sccLiftQueryStepClearSlot sccLiftQueryStepClearTag .finish
    extra (base := fun _ => sccLiftQueryStepClear.code) (host := sccLiftQueryStepProgram)
    (fun _ => rfl) (sccLiftQueryStepClear.run (host := fun _ => sccLiftQueryStepClear.code) rfl active)
  have entered : mount first = sccLiftQueryStepCfg (some .clearQuery) {base with query} := by
    apply congrArg (fun tapes : SccLiftQueryStepTapes =>
      (⟨some .clearQuery,sccLiftQueryStepInitial,tapes⟩ : SccLiftQueryStepHost.Cfg))
    funext port
    change StackIndexEmbedding.tapesAt sccLiftQueryStepClearSlot (fun i => (active i).map id) extra port =
      sccLiftQueryStepTapes {base with query} port
    by_cases atQuery : port=1
    · subst port
      change StackIndexEmbedding.tapesAt sccLiftQueryStepClearSlot (fun i => (active i).map id) extra
        (sccLiftQueryStepClearSlot 0) = _
      rw [StackIndexEmbedding.tapesAt_image,List.map_id]
      rfl
    · have outside (i : Fin 1) : sccLiftQueryStepClearSlot i ≠ port := fun same => atQuery same.symm
      rw [StackIndexEmbedding.tapesAt_extra _ _ _ outside]
      simp [extra,sccLiftQueryStepTapes,atQuery]
  have vacant : ∀ i, extra (sccLiftQueryStepClearSlot i) = [] := fun _ => rfl
  have singleton : ∀ i, last.stk i = if i=0 then mark else [] := by
    intro i
    fin_cases i
    rfl
  have returned : mount last = sccLiftQueryStepCfg (some .finish) {base with query := mark} := by
    have cleared : mount last =
        (⟨some .finish,sccLiftQueryStepInitial,Function.update extra 1 mark⟩ : SccLiftQueryStepHost.Cfg) :=
      StackIndexEmbedding.mountedReturn_singleton sccLiftQueryStepClearSlot sccLiftQueryStepClearTag
        .finish extra vacant rfl last 0 mark .finish sccLiftQueryStepInitial rfl rfl singleton
    rw [cleared]
    change (⟨some .finish,sccLiftQueryStepInitial,Function.update (sccLiftQueryStepTapes base) 1 mark⟩ :
      SccLiftQueryStepHost.Cfg) = _
    rw [sccLiftQueryStepSetQuery]
    rfl
  change SccLiftQueryStepRun (mount first) (mount last) (StackTapeDrain.mass active+1) at erased
  have mass : StackTapeDrain.mass active = query.length := by simp [StackTapeDrain.mass,active]
  rw [entered,returned,mass] at erased
  have finish : SccLiftQueryStepRun (sccLiftQueryStepCfg (some .finish) {base with query := mark})
      (steinerUnarySccLiftQueryStepHalted archive queue output) 1 := by
    refine ⟨⟨1,?_⟩,le_rfl⟩
    change some (⟨none,sccLiftQueryStepInitial,
      Function.update (sccLiftQueryStepTapes {base with query := mark}) 1 []⟩ : SccLiftQueryStepHost.Cfg) = _
    rw [sccLiftQueryStepSetQuery]
    rfl
  have run := sccLiftQueryStepThen erased finish
  exact ⟨run.toEvalsTo,run.steps_le_m.trans (by omega)⟩

/-- One selected-row lift takes quadratic time in its query and preserved archive. -/
noncomputable def steinerUnarySccLiftQueryStepClock : Polynomial ℕ :=
  Polynomial.C 26*Polynomial.X^2+Polynomial.C 52*Polynomial.X+Polynomial.C 9

/-- Lift exactly the next selected quotient arc while retaining the remaining queries and accumulated rows. -/
noncomputable def steinerUnarySccLiftQueryStepMachine_run {n : ℕ} (records : List (SccLiftQueryStepRecord n))
    (key : SccLiftQueryStepArc n) (queue output : SccLiftQueryStepWord) :
    let archive := encodeSteinerUnarySccLiftArchive records
    let query := (encodeSteinerUnaryCutRowStream [key]).reverse
    let reply := encodeSteinerUnarySccLiftBest (steinerUnarySccLiftRepresentative key records)
    let width := archive.length+query.length
    SccLiftQueryStepRun (steinerUnarySccLiftQueryStepStart archive (encodeSteinerUnarySccLiftQueryStep key queue) output)
      (steinerUnarySccLiftQueryStepHalted archive queue (reply++output))
      (steinerUnarySccLiftQueryStepClock.eval width) := by
  intro archive query reply width
  have read := sccLiftQueryStepReadRun key queue archive output
  have find := sccLiftQueryStepFindRun records key queue output
  have append := sccLiftQueryStepAppendRun queue output archive query reply
  have clear := sccLiftQueryStepClearRun queue (reply++output) archive query
  have run := sccLiftQueryStepThen (sccLiftQueryStepThen (sccLiftQueryStepThen read find) append) clear
  refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
  change query.length+steinerUnarySccLiftArchiveQueryClock.eval width+(2*reply.length+2)+(query.length+2) ≤ _
  have fit : reply.length ≤ archive.length := steinerUnarySccLiftRepresentative_length_le_archive records key
  simp only [steinerUnarySccLiftArchiveQueryClock,steinerUnarySccLiftQueryStepClock,Polynomial.eval_add,
    Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_C,Polynomial.eval_X]
  have framed : width = archive.length+query.length := rfl
  omega

end OnlineReachabilityPreservers
