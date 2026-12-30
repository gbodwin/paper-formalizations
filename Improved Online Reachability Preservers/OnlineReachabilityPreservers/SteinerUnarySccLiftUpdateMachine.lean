import OnlineReachabilityPreservers.SteinerUnarySccLiftMatchMachine

/-! Update one native SCC lift representative from the next crossing record. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev SccLiftUpdateArc (n : ℕ) := Fin n × Fin n
private abbrev SccLiftUpdateRecord (n : ℕ) := SccLiftUpdateArc n × SccLiftUpdateArc n
private abbrev SccLiftUpdateSymbol := SteinerGraphSeedStartSymbol
private abbrev SccLiftUpdateWord := List SccLiftUpdateSymbol
private abbrev SccLiftUpdateMatch := steinerUnarySccLiftMatchMachine
private abbrev SccLiftUpdateCompare := steinerUnarySccArcArchiveComparisonMachine

private instance : DecidableEq SccLiftUpdateSymbol :=
  inferInstanceAs (DecidableEq (Unit ⊕ (Bool ⊕ (Bool ⊕ Option Bool))))
private instance : Fintype SccLiftUpdateSymbol := SccLiftUpdateMatch.Γk₀Fin
private instance : Fintype SccLiftUpdateMatch.Λ := SccLiftUpdateMatch.ΛFin
private instance : Fintype SccLiftUpdateMatch.σ := SccLiftUpdateMatch.σFin
private instance : Fintype SccLiftUpdateCompare.Λ := SccLiftUpdateCompare.ΛFin
private instance : Fintype SccLiftUpdateCompare.σ := SccLiftUpdateCompare.σFin

private inductive SccLiftUpdateLabel where
  | matchRow (state : SccLiftUpdateMatch.Λ)
  | afterMatch
  | compare (state : SccLiftUpdateCompare.Λ)
  | afterCompare
  | eraseBest
  | takeMarker
  | moveCandidate (toBest : Bool)
  | eraseRows
  | finish
  deriving Fintype

private abbrev SccLiftUpdateRegister := Option SccLiftUpdateSymbol × SccLiftUpdateMatch.σ × SccLiftUpdateCompare.σ
private abbrev SccLiftUpdateCode :=
  StackMachineTag.Program (Fin 17) SccLiftUpdateSymbol SccLiftUpdateLabel SccLiftUpdateRegister
private def sccLiftUpdateInitial : SccLiftUpdateRegister :=
  (none,SccLiftUpdateMatch.initialState,SccLiftUpdateCompare.initialState)
private def sccLiftUpdateRecordSymbol (value : Option SccLiftUpdateSymbol) : SccLiftUpdateRegister :=
  (value,sccLiftUpdateInitial.2)
private def sccLiftUpdateNext (label : SccLiftUpdateLabel) : SccLiftUpdateCode :=
  load (fun _ => sccLiftUpdateInitial) (goto fun _ => label)
private def sccLiftUpdateIsTrue (value : Option SccLiftUpdateSymbol) : Bool :=
  decide (value=some (steinerGraphSeedWordSymbol (some true)))

private def sccLiftUpdateMatchSlots : Fin 16 ↪ Fin 17 where
  toFun i := ⟨i.val,i.isLt.trans (by decide)⟩
  inj' := fun _ _ same => Fin.ext (congrArg (Fin.val : Fin 17 → ℕ) same)

private def sccLiftUpdateComparePort (rank : ℕ) : ℕ :=
  if rank=0 then 2 else if rank=1 then 16 else rank+2
private def sccLiftUpdateCompareSlots : Fin 14 ↪ Fin 17 where
  toFun i := ⟨sccLiftUpdateComparePort i.val,by
    have upper := i.isLt
    unfold sccLiftUpdateComparePort
    split_ifs <;> omega⟩
  inj' := by
    intro a b same
    have ranks := congrArg (Fin.val : Fin 17 → ℕ) same
    change sccLiftUpdateComparePort a.val = sccLiftUpdateComparePort b.val at ranks
    apply Fin.ext
    have aBound := a.isLt
    have bBound := b.isLt
    unfold sccLiftUpdateComparePort at ranks
    split_ifs at ranks <;> omega

private def sccLiftUpdateMatchTag : StackMachineTag SccLiftUpdateSymbol SccLiftUpdateSymbol
    SccLiftUpdateMatch.Λ SccLiftUpdateLabel SccLiftUpdateMatch.σ SccLiftUpdateRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister r := (none,r,SccLiftUpdateCompare.initialState)
  readRegister := fun r => r.2.1
  writeLabel := .matchRow
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def sccLiftUpdateCompareTag : StackMachineTag SccLiftUpdateSymbol SccLiftUpdateSymbol
    SccLiftUpdateCompare.Λ SccLiftUpdateLabel SccLiftUpdateCompare.σ SccLiftUpdateRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister r := (none,SccLiftUpdateMatch.initialState,r)
  readRegister := fun r => r.2.2
  writeLabel := .compare
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def sccLiftUpdateErase {n : ℕ} (output : Fin n) :
    StackTapeDrain (Fin n) SccLiftUpdateSymbol Unit SccLiftUpdateRegister where
  ports := List.finRange n
  complete i := List.mem_finRange i
  output := output
  mark := steinerGraphSeedEarlyDivider
  again := ()
  initial := sccLiftUpdateInitial
  record := sccLiftUpdateRecordSymbol
  read := Prod.fst
  read_record _ := rfl

private def sccLiftUpdateBestSlot : Fin 1 ↪ Fin 17 where
  toFun _ := 16
  inj' := fun _ _ _ => Subsingleton.elim _ _
private def sccLiftUpdateRowsSlots : Fin 2 ↪ Fin 17 where
  toFun i := ⟨i.val+2,(Nat.add_lt_add_right i.isLt 2).trans (by decide)⟩
  inj' := by
    intro a b same
    have ranks := congrArg (Fin.val : Fin 17 → ℕ) same
    change a.val+2 = b.val+2 at ranks
    exact Fin.ext (Nat.add_right_cancel ranks)

private def sccLiftUpdateEraseTag (label : SccLiftUpdateLabel) :
    StackMachineTag SccLiftUpdateSymbol SccLiftUpdateSymbol Unit SccLiftUpdateLabel SccLiftUpdateRegister SccLiftUpdateRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister := id
  readRegister := id
  writeLabel := fun _ => label
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def sccLiftUpdateMove (toBest : Bool) :
    StackPrefixMove (Fin 17) SccLiftUpdateSymbol SccLiftUpdateLabel SccLiftUpdateRegister where
  source := if toBest then 4 else 2
  destination := if toBest then 16 else 4
  apart := by cases toBest <;> decide
  delimiter := none
  insert := []
  again := .moveCandidate toBest
  after := some (if toBest then .eraseRows else .moveCandidate true)
  initial := sccLiftUpdateInitial
  record := sccLiftUpdateRecordSymbol
  read := Prod.fst
  read_record _ := rfl

private def sccLiftUpdateProgram : SccLiftUpdateLabel → SccLiftUpdateCode
  | .matchRow state => StackIndexEmbedding.statement sccLiftUpdateMatchSlots <|
      sccLiftUpdateMatchTag.returningStatement .afterMatch (SccLiftUpdateMatch.m state)
  | .afterMatch => pop 11 (fun _ _ => sccLiftUpdateInitial) <|
      pop 11 (fun _ value => sccLiftUpdateRecordSymbol value) <|
      branch (fun r => sccLiftUpdateIsTrue r.1)
        (peek 16 (fun _ value => sccLiftUpdateRecordSymbol value) <|
          branch (fun r => r.1.isSome)
            (sccLiftUpdateNext (.compare SccLiftUpdateCompare.main)) (sccLiftUpdateNext .eraseBest))
        (sccLiftUpdateNext .eraseRows)
  | .compare state => StackIndexEmbedding.statement sccLiftUpdateCompareSlots <|
      sccLiftUpdateCompareTag.returningStatement .afterCompare (SccLiftUpdateCompare.m state)
  | .afterCompare => pop 11 (fun _ value => sccLiftUpdateRecordSymbol value) <|
      pop 11 (fun r _ => r) <|
      branch (fun r => sccLiftUpdateIsTrue r.1) (sccLiftUpdateNext .eraseBest) (sccLiftUpdateNext .eraseRows)
  | .eraseBest => StackIndexEmbedding.statement sccLiftUpdateBestSlot <|
      (sccLiftUpdateEraseTag .eraseBest).returningStatement .takeMarker (sccLiftUpdateErase (0 : Fin 1)).code
  | .takeMarker => pop 16 (fun _ _ => sccLiftUpdateInitial) (sccLiftUpdateNext (.moveCandidate false))
  | .moveCandidate toBest => (sccLiftUpdateMove toBest).code
  | .eraseRows => StackIndexEmbedding.statement sccLiftUpdateRowsSlots <|
      (sccLiftUpdateEraseTag .eraseRows).returningStatement .finish (sccLiftUpdateErase (0 : Fin 2)).code
  | .finish => pop 2 (fun _ _ => sccLiftUpdateInitial) halt

/-- Test the next projected key and update the saved representative only when justified. -/
abbrev steinerUnarySccLiftUpdateMachine : FinTM2 where
  K := Fin 17
  k₀ := 0
  k₁ := 16
  Γ _ := SccLiftUpdateSymbol
  Λ := SccLiftUpdateLabel
  σ := SccLiftUpdateRegister
  main := .matchRow SccLiftUpdateMatch.main
  initialState := sccLiftUpdateInitial
  m := sccLiftUpdateProgram

private abbrev SccLiftUpdateHost := steinerUnarySccLiftUpdateMachine
private abbrev SccLiftUpdateTapes := Fin 17 → SccLiftUpdateWord
private def sccLiftUpdateArchive {n : ℕ} (arc : SccLiftUpdateArc n) : SccLiftUpdateWord :=
  (encodeSteinerUnaryCutRowStream [arc]).reverse

/-- An empty tape encodes no representative, and an archived row encodes a chosen arc. -/
def encodeSteinerUnarySccLiftBest {n : ℕ} (previous : Option (SccLiftUpdateArc n)) : SccLiftUpdateWord :=
  previous.elim [] sccLiftUpdateArchive

private structure SccLiftUpdateFields where
  stream : SccLiftUpdateWord := []
  query : SccLiftUpdateWord := []
  original : SccLiftUpdateWord := []
  projection : SccLiftUpdateWord := []
  scratch : SccLiftUpdateWord := []
  reply : SccLiftUpdateWord := []
  best : SccLiftUpdateWord := []

private def sccLiftUpdateTapes (f : SccLiftUpdateFields) : SccLiftUpdateTapes :=
  fun port => if port=0 then f.stream else if port=1 then f.query else if port=2 then f.original else
    if port=3 then f.projection else if port=4 then f.scratch else if port=11 then f.reply else if port=16 then f.best else []
private def sccLiftUpdateCfg (label : Option SccLiftUpdateLabel) (f : SccLiftUpdateFields) : SccLiftUpdateHost.Cfg :=
  ⟨label,sccLiftUpdateInitial,sccLiftUpdateTapes f⟩
private abbrev SccLiftUpdateRun (first last : SccLiftUpdateHost.Cfg) (ticks : ℕ) :=
  EvalsToInTime SccLiftUpdateHost.step first (some last) ticks

/-- The record stream, reversed query, and optional best row live on tapes zero, one, and sixteen. -/
def steinerUnarySccLiftUpdateStart (stream query best : SccLiftUpdateWord) : steinerUnarySccLiftUpdateMachine.Cfg :=
  sccLiftUpdateCfg (some (.matchRow SccLiftUpdateMatch.main)) {stream,query,best}

/-- Return the updated representative and the unchanged query and continuation with vacant scratch tapes. -/
def steinerUnarySccLiftUpdateHalted (stream query best : SccLiftUpdateWord) : steinerUnarySccLiftUpdateMachine.Cfg :=
  sccLiftUpdateCfg none {stream,query,best}

private def sccLiftUpdateOne {first last : SccLiftUpdateHost.Cfg}
    (step : SccLiftUpdateHost.step first = some last) : SccLiftUpdateRun first last 1 :=
  ⟨⟨1,step⟩,le_rfl⟩

private def sccLiftUpdateThen {first middle last : SccLiftUpdateHost.Cfg} {x y : ℕ}
    (before : SccLiftUpdateRun first middle x) (after : SccLiftUpdateRun middle last y) :
    SccLiftUpdateRun first last (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ before after

private theorem sccLiftUpdateMatchTapeShape (f : SccLiftUpdateFields) (live : Fin 16 → SccLiftUpdateWord)
    (shape : ∀ i, live i = sccLiftUpdateTapes f (sccLiftUpdateMatchSlots i)) :
    StackIndexEmbedding.tapesAt sccLiftUpdateMatchSlots (fun i => (live i).map id)
      (sccLiftUpdateTapes {best := f.best}) = sccLiftUpdateTapes f := by
  funext port
  by_cases inside : port.val < 16
  · let i : Fin 16 := ⟨port.val,inside⟩
    have mounted : sccLiftUpdateMatchSlots i = port := Fin.ext rfl
    rw [← mounted,StackIndexEmbedding.tapesAt_image,List.map_id,shape]
  · have outside (i : Fin 16) : sccLiftUpdateMatchSlots i ≠ port := by
      intro equal
      apply inside
      rw [← equal]
      exact i.isLt
    rw [StackIndexEmbedding.tapesAt_extra _ _ _ outside]
    have last : port=16 := by
      apply Fin.ext
      have upper := port.isLt
      change port.val=16
      omega
    subst port
    rfl

private noncomputable def sccLiftUpdateMatchRun {n : ℕ} (row : SccLiftUpdateRecord n) (key : SccLiftUpdateArc n)
    (suffix best : SccLiftUpdateWord) :
    let stream := encodeSteinerUnarySccLiftRecord row suffix
    let query := sccLiftUpdateArchive key
    let size := (encodeSteinerUnarySccLiftRecord row []).length+query.length
    SccLiftUpdateRun (steinerUnarySccLiftUpdateStart stream query best)
      (sccLiftUpdateCfg (some .afterMatch)
        {stream := suffix,query,best,original := sccLiftUpdateArchive row.1,
          projection := sccLiftUpdateArchive row.2,reply := steinerUnarySccArcComparisonReply row.2 key})
      (steinerUnarySccLiftMatchClock.eval size) := by
  intro stream query size
  let original := sccLiftUpdateArchive row.1
  let projection := sccLiftUpdateArchive row.2
  let reply := steinerUnarySccArcComparisonReply row.2 key
  let first := steinerUnarySccLiftMatchStart stream query
  let last := steinerUnarySccLiftMatchHalted suffix query original projection reply
  let extra := sccLiftUpdateTapes {best}
  let mount := StackIndexEmbedding.mountedReturn sccLiftUpdateMatchSlots sccLiftUpdateMatchTag .afterMatch extra
  have native := StackIndexEmbedding.mountedReturn_run sccLiftUpdateMatchSlots sccLiftUpdateMatchTag
    .afterMatch extra (base := SccLiftUpdateMatch.m) (host := sccLiftUpdateProgram)
    (fun _ => rfl) (steinerUnarySccLiftMatchMachine_run row key suffix)
  have entered : mount first = steinerUnarySccLiftUpdateStart stream query best := by
    apply congrArg (fun tapes : SccLiftUpdateTapes =>
      (⟨some (.matchRow SccLiftUpdateMatch.main),sccLiftUpdateInitial,tapes⟩ : SccLiftUpdateHost.Cfg))
    apply sccLiftUpdateMatchTapeShape {stream,query,best} first.stk
    intro i
    fin_cases i <;> rfl
  have returned : mount last = sccLiftUpdateCfg (some .afterMatch)
      {stream := suffix,query,original,projection,reply,best} := by
    apply congrArg (fun tapes : SccLiftUpdateTapes => (⟨some .afterMatch,sccLiftUpdateInitial,tapes⟩ : SccLiftUpdateHost.Cfg))
    apply sccLiftUpdateMatchTapeShape {stream := suffix,query,original,projection,reply,best} last.stk
    intro i
    fin_cases i <;> rfl
  change SccLiftUpdateRun (mount first) (mount last) (steinerUnarySccLiftMatchClock.eval size) at native
  rw [entered,returned] at native
  exact native

private theorem sccLiftUpdateCompareTapeShape (stream query original projection reply best : SccLiftUpdateWord)
    (live : Fin 14 → SccLiftUpdateWord)
    (shape : ∀ i, live i = sccLiftUpdateTapes {stream,query,original,projection,reply,best}
      (sccLiftUpdateCompareSlots i)) :
    StackIndexEmbedding.tapesAt sccLiftUpdateCompareSlots (fun i => (live i).map id)
      (sccLiftUpdateTapes {stream,query,projection}) =
        sccLiftUpdateTapes {stream,query,original,projection,reply,best} := by
  funext port
  by_cases mounted : ∃ i, sccLiftUpdateCompareSlots i = port
  · obtain ⟨i,rfl⟩ := mounted
    rw [StackIndexEmbedding.tapesAt_image,List.map_id,shape]
  · have outside (i : Fin 14) : sccLiftUpdateCompareSlots i ≠ port := fun same => mounted ⟨i,same⟩
    have originalFree : port ≠ 2 := (outside 0).symm
    have replyFree : port ≠ 11 := (outside 9).symm
    have bestFree : port ≠ 16 := (outside 1).symm
    rw [StackIndexEmbedding.tapesAt_extra _ _ _ outside]
    simp only [sccLiftUpdateTapes,originalFree,replyFree,bestFree,ite_false]

private noncomputable def sccLiftUpdateCompareRun {n : ℕ} (candidate current : SccLiftUpdateArc n)
    (stream query projection : SccLiftUpdateWord) :
    let original := sccLiftUpdateArchive candidate
    let best := sccLiftUpdateArchive current
    let reply := steinerUnarySccArcComparisonReply candidate current
    SccLiftUpdateRun
      (sccLiftUpdateCfg (some (.compare SccLiftUpdateCompare.main)) {stream,query,original,projection,best})
      (sccLiftUpdateCfg (some .afterCompare) {stream,query,original,projection,best,reply})
      (steinerUnarySccArcArchiveComparisonClock.eval (original.length+best.length)) := by
  intro original best reply
  let first := steinerUnarySccArcArchiveComparisonStart original best
  let last := steinerUnarySccArcArchiveComparisonHalted original best reply
  let extra := sccLiftUpdateTapes {stream,query,projection}
  let mount := StackIndexEmbedding.mountedReturn sccLiftUpdateCompareSlots sccLiftUpdateCompareTag .afterCompare extra
  have native := StackIndexEmbedding.mountedReturn_run sccLiftUpdateCompareSlots sccLiftUpdateCompareTag
    .afterCompare extra (base := SccLiftUpdateCompare.m) (host := sccLiftUpdateProgram)
    (fun _ => rfl) (steinerUnarySccArcArchiveComparisonMachine_run candidate current)
  have entered : mount first = sccLiftUpdateCfg (some (.compare SccLiftUpdateCompare.main))
      {stream,query,original,projection,best} := by
    apply congrArg (fun tapes : SccLiftUpdateTapes =>
      (⟨some (.compare SccLiftUpdateCompare.main),sccLiftUpdateInitial,tapes⟩ : SccLiftUpdateHost.Cfg))
    apply sccLiftUpdateCompareTapeShape stream query original projection [] best first.stk
    intro i
    fin_cases i <;> rfl
  have returned : mount last = sccLiftUpdateCfg (some .afterCompare) {stream,query,original,projection,best,reply} := by
    apply congrArg (fun tapes : SccLiftUpdateTapes => (⟨some .afterCompare,sccLiftUpdateInitial,tapes⟩ : SccLiftUpdateHost.Cfg))
    apply sccLiftUpdateCompareTapeShape stream query original projection reply best last.stk
    intro i
    fin_cases i <;> rfl
  change SccLiftUpdateRun (mount first) (mount last)
    (steinerUnarySccArcArchiveComparisonClock.eval (original.length+best.length)) at native
  rw [entered,returned] at native
  exact native

private theorem sccLiftUpdateSetReply (f : SccLiftUpdateFields) (word : SccLiftUpdateWord) :
    Function.update (sccLiftUpdateTapes f) 11 word = sccLiftUpdateTapes {f with reply := word} := by
  funext port
  by_cases same : port=11
  · subst port
    rfl
  · simp [sccLiftUpdateTapes,same]

private theorem sccLiftUpdateSetBest (f : SccLiftUpdateFields) (word : SccLiftUpdateWord) :
    Function.update (sccLiftUpdateTapes f) 16 word = sccLiftUpdateTapes {f with best := word} := by
  funext port
  by_cases same : port=16
  · subst port
    rfl
  · simp [sccLiftUpdateTapes,same]

private theorem sccLiftUpdateSetOriginal (f : SccLiftUpdateFields) (word : SccLiftUpdateWord) :
    Function.update (sccLiftUpdateTapes f) 2 word = sccLiftUpdateTapes {f with original := word} := by
  funext port
  by_cases same : port=2
  · subst port
    rfl
  · simp [sccLiftUpdateTapes,same]

private theorem sccLiftUpdateSetScratch (f : SccLiftUpdateFields) (word : SccLiftUpdateWord) :
    Function.update (sccLiftUpdateTapes f) 4 word = sccLiftUpdateTapes {f with scratch := word} := by
  funext port
  by_cases same : port=4
  · subst port
    rfl
  · simp [sccLiftUpdateTapes,same]

private def sccLiftUpdateFlag (value : Bool) : SccLiftUpdateSymbol := steinerGraphSeedWordSymbol (some value)

private theorem sccLiftUpdateFlag_read (value : Bool) :
    sccLiftUpdateIsTrue (some (sccLiftUpdateFlag value)) = value := by
  cases value <;> rfl

private theorem sccLiftUpdateBest_live {n : ℕ} (previous : Option (SccLiftUpdateArc n)) :
    (encodeSteinerUnarySccLiftBest previous).head?.isSome = previous.isSome := by
  cases previous with
  | none => rfl
  | some arc =>
    change ((encodeSteinerUnaryCutRowStream [arc]).reverse).head?.isSome = true
    simp only [encodeSteinerUnaryCutRowStream,List.map_cons,steinerUnaryArcValues,encodeSteinerUnaryArcRows_cons,
      show encodeSteinerUnaryArcRows [] = [] by rfl,List.map_append,List.map_nil,List.reverse_append,
      List.reverse_cons,List.reverse_nil,List.append_assoc,List.singleton_append,List.nil_append]
    rfl

private def sccLiftUpdateMatchNext (matched hasBest : Bool) : SccLiftUpdateLabel :=
  if matched then
    if hasBest then .compare SccLiftUpdateCompare.main else .eraseBest
  else .eraseRows

private def sccLiftUpdateGateMatch (f : SccLiftUpdateFields) (less matched : Bool)
    (flags : f.reply = [sccLiftUpdateFlag less,sccLiftUpdateFlag matched]) :
    SccLiftUpdateRun (sccLiftUpdateCfg (some .afterMatch) f)
      (sccLiftUpdateCfg (some (sccLiftUpdateMatchNext matched f.best.head?.isSome)) {f with reply := []}) 1 := by
  apply sccLiftUpdateOne
  change some (TM2.stepAux (sccLiftUpdateProgram .afterMatch) sccLiftUpdateInitial (sccLiftUpdateTapes f)) = _
  have replyAt (g : SccLiftUpdateFields) : sccLiftUpdateTapes g 11 = g.reply := rfl
  have bestAt (g : SccLiftUpdateFields) : sccLiftUpdateTapes g 16 = g.best := rfl
  simp only [sccLiftUpdateProgram,TM2.stepAux,sccLiftUpdateNext,sccLiftUpdateRecordSymbol,sccLiftUpdateSetReply,
    replyAt,bestAt,flags,List.tail_cons,List.head?_cons,sccLiftUpdateFlag_read]
  cases matched <;> cases f.best.head?.isSome <;> simp only [sccLiftUpdateMatchNext,
    Bool.cond_false,Bool.cond_true,ite_true,Bool.false_eq_true,ite_false] <;> rfl

private def sccLiftUpdateGateCompare (f : SccLiftUpdateFields) (less same : Bool)
    (flags : f.reply = [sccLiftUpdateFlag less,sccLiftUpdateFlag same]) :
    SccLiftUpdateRun (sccLiftUpdateCfg (some .afterCompare) f)
      (sccLiftUpdateCfg (some (if less then .eraseBest else .eraseRows)) {f with reply := []}) 1 := by
  apply sccLiftUpdateOne
  change some (TM2.stepAux (sccLiftUpdateProgram .afterCompare) sccLiftUpdateInitial (sccLiftUpdateTapes f)) = _
  have replyAt (g : SccLiftUpdateFields) : sccLiftUpdateTapes g 11 = g.reply := rfl
  simp only [sccLiftUpdateProgram,TM2.stepAux,sccLiftUpdateNext,sccLiftUpdateRecordSymbol,sccLiftUpdateSetReply,
    replyAt,flags,List.tail_cons,List.head?_cons,sccLiftUpdateFlag_read]
  cases less <;> rfl

private noncomputable def sccLiftUpdateDrainRun {m : ℕ} (slots : Fin m ↪ Fin 17)
    (phase after : SccLiftUpdateLabel) (output : Fin m)
    (on : sccLiftUpdateProgram phase = StackIndexEmbedding.statement slots
      ((sccLiftUpdateEraseTag phase).returningStatement after (sccLiftUpdateErase output).code))
    (words : Fin m → SccLiftUpdateWord) (extra : SccLiftUpdateTapes)
    (vacant : ∀ i, extra (slots i) = []) :
    SccLiftUpdateRun
      ⟨some phase,sccLiftUpdateInitial,StackIndexEmbedding.tapesAt slots (fun i => (words i).map id) extra⟩
      ⟨some after,sccLiftUpdateInitial,Function.update extra (slots output) [steinerGraphSeedEarlyDivider]⟩
      (StackTapeDrain.mass words+1) := by
  let mark := [steinerGraphSeedEarlyDivider]
  let done : TM2.Cfg (fun _ : Fin m => SccLiftUpdateSymbol) Unit SccLiftUpdateRegister :=
    ⟨none,sccLiftUpdateInitial,Function.update (fun _ => []) output mark⟩
  let part := sccLiftUpdateErase output
  have cleared := part.run (host := fun _ => part.code) rfl words
  have mounted := StackIndexEmbedding.mountedReturn_run slots (sccLiftUpdateEraseTag phase) after extra
    (base := fun _ => part.code) (host := sccLiftUpdateProgram) (fun _ => on) cleared
  have tapes : ∀ i, done.stk i = if i=output then mark else [] := by
    intro i
    by_cases atOutput : i=output <;> simp [done,atOutput]
  have returned := StackIndexEmbedding.mountedReturn_singleton slots (sccLiftUpdateEraseTag phase) after
    extra vacant rfl done output mark after sccLiftUpdateInitial rfl rfl tapes
  change SccLiftUpdateRun _
    (StackIndexEmbedding.mountedReturn slots (sccLiftUpdateEraseTag phase) after extra done)
    (StackTapeDrain.mass words+1) at mounted
  rw [returned] at mounted
  exact mounted

private noncomputable def sccLiftUpdateEraseBestRun (stream query original projection best : SccLiftUpdateWord) :
    SccLiftUpdateRun (sccLiftUpdateCfg (some .eraseBest) {stream,query,original,projection,best})
      (sccLiftUpdateCfg (some (.moveCandidate false)) {stream,query,original,projection}) (best.length+2) := by
  let f : SccLiftUpdateFields := {stream,query,original,projection}
  let extra := sccLiftUpdateTapes f
  let active : Fin 1 → SccLiftUpdateWord := fun _ => best
  let mark := [steinerGraphSeedEarlyDivider]
  have vacant : ∀ i, extra (sccLiftUpdateBestSlot i) = [] := fun _ => rfl
  have erased := sccLiftUpdateDrainRun sccLiftUpdateBestSlot .eraseBest .takeMarker 0 rfl active extra vacant
  have started : StackIndexEmbedding.tapesAt sccLiftUpdateBestSlot (fun i => (active i).map id) extra =
      sccLiftUpdateTapes {f with best := best} := by
    funext port
    by_cases atBest : port=16
    · subst port
      change StackIndexEmbedding.tapesAt sccLiftUpdateBestSlot (fun i => (active i).map id) extra
        (sccLiftUpdateBestSlot 0) = _
      rw [StackIndexEmbedding.tapesAt_image,List.map_id]
      rfl
    · have outside (i : Fin 1) : sccLiftUpdateBestSlot i ≠ port := fun same => atBest same.symm
      rw [StackIndexEmbedding.tapesAt_extra _ _ _ outside]
      simp [extra,sccLiftUpdateTapes,atBest]
  have ended : Function.update extra (sccLiftUpdateBestSlot 0) mark = sccLiftUpdateTapes {f with best := mark} :=
    sccLiftUpdateSetBest f mark
  have mass : StackTapeDrain.mass active = best.length := by simp [StackTapeDrain.mass,active]
  rw [started,ended,mass] at erased
  have take : SccLiftUpdateRun (sccLiftUpdateCfg (some .takeMarker) {f with best := mark})
      (sccLiftUpdateCfg (some (.moveCandidate false)) f) 1 := by
    apply sccLiftUpdateOne
    change some (⟨some (.moveCandidate false),sccLiftUpdateInitial,
      Function.update (sccLiftUpdateTapes {f with best := mark}) 16 []⟩ : SccLiftUpdateHost.Cfg) = _
    rw [sccLiftUpdateSetBest]
    rfl
  have run := sccLiftUpdateThen erased take
  exact ⟨run.toEvalsTo,run.steps_le_m.trans (by omega)⟩

private def sccLiftUpdateMoveRun (stream query original projection : SccLiftUpdateWord) :
    SccLiftUpdateRun (sccLiftUpdateCfg (some (.moveCandidate false)) {stream,query,original,projection})
      (sccLiftUpdateCfg (some .eraseRows) {stream,query,projection,best := original}) (2*original.length+2) := by
  let f : SccLiftUpdateFields := {stream,query,original,projection}
  let first := sccLiftUpdateTapes f
  have reverse := (sccLiftUpdateMove false).runAll (host := sccLiftUpdateProgram)
    rfl original first rfl rfl
  change SccLiftUpdateRun (sccLiftUpdateCfg (some (.moveCandidate false)) f)
    ⟨some (.moveCandidate true),sccLiftUpdateInitial,Function.update (Function.update first 4 (original.reverse++[])) 2 []⟩
    (original.length+1) at reverse
  simp only [first,List.append_nil,sccLiftUpdateSetScratch,sccLiftUpdateSetOriginal] at reverse
  let next : SccLiftUpdateFields := {stream,query,projection,scratch := original.reverse}
  let second := sccLiftUpdateTapes next
  have restore := (sccLiftUpdateMove true).runAll (host := sccLiftUpdateProgram)
    rfl original.reverse second rfl rfl
  change SccLiftUpdateRun (sccLiftUpdateCfg (some (.moveCandidate true)) next)
    ⟨some .eraseRows,sccLiftUpdateInitial,Function.update (Function.update second 16 (original.reverse.reverse++[])) 4 []⟩
    (original.reverse.length+1) at restore
  simp only [second,List.append_nil,List.reverse_reverse,List.length_reverse,sccLiftUpdateSetBest,sccLiftUpdateSetScratch] at restore
  have run := sccLiftUpdateThen reverse restore
  exact ⟨run.toEvalsTo,run.steps_le_m.trans (by omega)⟩

private noncomputable def sccLiftUpdateEraseRowsRun (stream query original projection best : SccLiftUpdateWord) :
    SccLiftUpdateRun (sccLiftUpdateCfg (some .eraseRows) {stream,query,original,projection,best})
      (steinerUnarySccLiftUpdateHalted stream query best) (original.length+projection.length+2) := by
  let f : SccLiftUpdateFields := {stream,query,best}
  let extra := sccLiftUpdateTapes f
  let active : Fin 2 → SccLiftUpdateWord := ![original,projection]
  let mark := [steinerGraphSeedEarlyDivider]
  have vacant : ∀ i, extra (sccLiftUpdateRowsSlots i) = [] := by
    intro i
    fin_cases i <;> rfl
  have erased := sccLiftUpdateDrainRun sccLiftUpdateRowsSlots .eraseRows .finish 0 rfl active extra vacant
  have started : StackIndexEmbedding.tapesAt sccLiftUpdateRowsSlots (fun i => (active i).map id) extra =
      sccLiftUpdateTapes {f with original,projection} := by
    funext port
    by_cases used : ∃ i, sccLiftUpdateRowsSlots i = port
    · obtain ⟨i,rfl⟩ := used
      rw [StackIndexEmbedding.tapesAt_image,List.map_id]
      fin_cases i <;> rfl
    · have outside (i : Fin 2) : sccLiftUpdateRowsSlots i ≠ port := fun same => used ⟨i,same⟩
      have notOriginal : port ≠ 2 := (outside 0).symm
      have notProjection : port ≠ 3 := (outside 1).symm
      rw [StackIndexEmbedding.tapesAt_extra _ _ _ outside]
      simp [extra,sccLiftUpdateTapes,notOriginal,notProjection]
  have ended : Function.update extra (sccLiftUpdateRowsSlots 0) mark = sccLiftUpdateTapes {f with original := mark} :=
    sccLiftUpdateSetOriginal f mark
  have mass : StackTapeDrain.mass active = original.length+projection.length := by
    rw [StackTapeDrain.mass,Fin.sum_univ_two]
    rfl
  rw [started,ended,mass] at erased
  have finish : SccLiftUpdateRun (sccLiftUpdateCfg (some .finish) {f with original := mark})
      (steinerUnarySccLiftUpdateHalted stream query best) 1 := by
    apply sccLiftUpdateOne
    change some (⟨none,sccLiftUpdateInitial,
      Function.update (sccLiftUpdateTapes {f with original := mark}) 2 []⟩ : SccLiftUpdateHost.Cfg) = _
    rw [sccLiftUpdateSetOriginal]
    rfl
  have run := sccLiftUpdateThen erased finish
  exact ⟨run.toEvalsTo,run.steps_le_m.trans (by omega)⟩

private noncomputable def sccLiftUpdateSelectRun (stream query original projection best : SccLiftUpdateWord) :
    SccLiftUpdateRun (sccLiftUpdateCfg (some .eraseBest) {stream,query,original,projection,best})
      (steinerUnarySccLiftUpdateHalted stream query original)
      (best.length+2*original.length+projection.length+6) := by
  have clear := sccLiftUpdateEraseBestRun stream query original projection best
  have move := sccLiftUpdateMoveRun stream query original projection
  have finish := sccLiftUpdateEraseRowsRun stream query [] projection original
  have run := sccLiftUpdateThen (sccLiftUpdateThen clear move) finish
  exact ⟨run.toEvalsTo,run.steps_le_m.trans (by simp; omega)⟩

private theorem sccLiftUpdateRecord_size {n : ℕ} (row : SccLiftUpdateRecord n) :
    (encodeSteinerUnarySccLiftRecord row []).length =
      (sccLiftUpdateArchive row.1).length+(sccLiftUpdateArchive row.2).length := by
  simp only [encodeSteinerUnarySccLiftRecord,encodeSteinerUnarySccProjectionRecords,List.flatMap_cons,
    List.flatMap_nil,List.append_nil,List.length_append,sccLiftUpdateArchive,List.length_reverse]

/-- Matching and updating one representative take linear time in the three active words. -/
noncomputable def steinerUnarySccLiftUpdateClock : Polynomial ℕ :=
  Polynomial.C 26*Polynomial.X+Polynomial.C 47

/-- Execute the exact least-representative update and preserve the query and entire continuation. -/
noncomputable def steinerUnarySccLiftUpdateMachine_run {n : ℕ} (row : SccLiftUpdateRecord n)
    (key : SccLiftUpdateArc n) (previous : Option (SccLiftUpdateArc n)) (suffix : SccLiftUpdateWord) :
    let query := sccLiftUpdateArchive key
    let best := encodeSteinerUnarySccLiftBest previous
    let width := (encodeSteinerUnarySccLiftRecord row []).length+query.length+best.length
    let result := encodeSteinerUnarySccLiftBest (steinerUnarySccLiftChoose key row previous)
    SccLiftUpdateRun (steinerUnarySccLiftUpdateStart (encodeSteinerUnarySccLiftRecord row suffix) query best)
      (steinerUnarySccLiftUpdateHalted suffix query result) (steinerUnarySccLiftUpdateClock.eval width) := by
  intro query best width result
  let original := sccLiftUpdateArchive row.1
  let projection := sccLiftUpdateArchive row.2
  let reply := steinerUnarySccArcComparisonReply row.2 key
  let f : SccLiftUpdateFields := {stream := suffix,query,original,projection,best,reply}
  have found := sccLiftUpdateMatchRun row key suffix best
  have gate := sccLiftUpdateGateMatch f (decide (toLex row.2 < toLex key)) (decide (row.2=key)) rfl
  have seen : f.best.head?.isSome = previous.isSome := sccLiftUpdateBest_live previous
  rw [seen] at gate
  have framed : (encodeSteinerUnarySccLiftRecord row []).length = original.length+projection.length :=
    sccLiftUpdateRecord_size row
  have continuation : SccLiftUpdateRun (sccLiftUpdateCfg (some .afterMatch) f)
      (steinerUnarySccLiftUpdateHalted suffix query result) (14*width+27) := by
    by_cases matched : row.2=key
    · cases previous with
      | none =>
        simp [matched,sccLiftUpdateMatchNext,f] at gate
        have selected := sccLiftUpdateSelectRun suffix query original projection best
        have run := sccLiftUpdateThen gate selected
        have goal : result = original := by simp [result,matched,steinerUnarySccLiftChoose,encodeSteinerUnarySccLiftBest,original]
        rw [goal]
        refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
        simp only [width,framed]
        omega
      | some current =>
        simp [matched,sccLiftUpdateMatchNext,f] at gate
        have compare := sccLiftUpdateCompareRun row.1 current suffix query projection
        let compareReply := steinerUnarySccArcComparisonReply row.1 current
        let after : SccLiftUpdateFields := {stream := suffix,query,original,projection,best,reply := compareReply}
        have pick := sccLiftUpdateGateCompare after (decide (toLex row.1 < toLex current)) (decide (row.1=current)) rfl
        have compared := sccLiftUpdateThen (sccLiftUpdateThen gate compare) pick
        by_cases earlier : toLex row.1 < toLex current
        · simp [earlier,after] at compared
          have selected := sccLiftUpdateSelectRun suffix query original projection best
          have run := sccLiftUpdateThen compared selected
          have goal : result = original := by
            simp [result,matched,earlier,steinerUnarySccLiftChoose,encodeSteinerUnarySccLiftBest,original]
          rw [goal]
          refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
          simp only [width,framed,original,projection,query,best,encodeSteinerUnarySccLiftBest,Option.elim,
            steinerUnarySccArcArchiveComparisonClock,Polynomial.eval_C,
            Polynomial.eval_X,Polynomial.eval_mul,Polynomial.eval_add]
          omega
        · simp [earlier,after] at compared
          have retained := sccLiftUpdateEraseRowsRun suffix query original projection best
          have run := sccLiftUpdateThen compared retained
          have goal : result = best := by
            simp [result,best,matched,earlier,steinerUnarySccLiftChoose]
          rw [goal]
          refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
          simp only [width,framed,original,projection,query,best,encodeSteinerUnarySccLiftBest,Option.elim,
            steinerUnarySccArcArchiveComparisonClock,Polynomial.eval_C,
            Polynomial.eval_X,Polynomial.eval_mul,Polynomial.eval_add]
          omega
    · simp [matched,sccLiftUpdateMatchNext,f] at gate
      have retained := sccLiftUpdateEraseRowsRun suffix query original projection best
      have run := sccLiftUpdateThen gate retained
      have goal : result = best := by simp [result,best,matched,steinerUnarySccLiftChoose]
      rw [goal]
      refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
      simp only [width,framed]
      omega
  have run := sccLiftUpdateThen found continuation
  refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
  simp only [width,query,steinerUnarySccLiftMatchClock,steinerUnarySccLiftUpdateClock,Polynomial.eval_C,
    Polynomial.eval_X,Polynomial.eval_mul,Polynomial.eval_add]
  omega

end OnlineReachabilityPreservers
