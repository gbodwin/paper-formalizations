import OnlineReachabilityPreservers.SteinerUnaryThinScaledRankRecord
import OnlineReachabilityPreservers.SteinerThinRescaledThresholds
import OnlineReachabilityPreservers.SteinerUnaryThinRoundedRowsMachine

/-! Re-encode every threshold in the native reverse archive without changing the arc order. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev ThinScalePacketChild := steinerUnaryThinScaledRankRecordMachine
private abbrev ThinScalePacketSymbol := SteinerGraphSeedStartSymbol
private abbrev ThinScalePacketWord := List ThinScalePacketSymbol
private abbrev ThinScalePacketPort := Fin 14

private instance : Fintype ThinScalePacketChild.Λ := ThinScalePacketChild.ΛFin
private instance : Fintype ThinScalePacketChild.σ := ThinScalePacketChild.σFin

private inductive ThinScalePacketLabel where
  | unpack
  | next
  | endpoint (second : Bool)
  | scale (state : ThinScalePacketChild.Λ)
  deriving Fintype

private abbrev ThinScalePacketRegister := Option ThinScalePacketSymbol × ThinScalePacketChild.σ
private abbrev ThinScalePacketCode :=
  StackMachineTag.Program ThinScalePacketPort ThinScalePacketSymbol ThinScalePacketLabel ThinScalePacketRegister

private def thinScalePacketRemember (word : Option ThinScalePacketSymbol) : ThinScalePacketRegister :=
  (word,ThinScalePacketChild.initialState)

private def thinScalePacketInitial : ThinScalePacketRegister := thinScalePacketRemember none
private def thinScalePacketSlots : Fin 13 ↪ ThinScalePacketPort := Fin.castAddEmb 1
private def thinScalePacketEntry : ThinScalePacketLabel := .scale ThinScalePacketChild.main
private def thinScalePacketEnd : ThinScalePacketSymbol := steinerGraphSeedWordSymbol none
private def thinScalePacketMark : ThinScalePacketSymbol := Sum.inl ()
private def thinScalePacketBit (bit : Bool) : ThinScalePacketSymbol := steinerGraphSeedWordSymbol (some bit)
private def thinScalePacketTallies (n : ℕ) : ThinScalePacketWord := List.replicate n (thinScalePacketBit true)

private def thinScalePacketTag :
    StackMachineTag ThinScalePacketSymbol ThinScalePacketSymbol ThinScalePacketChild.Λ ThinScalePacketLabel
      ThinScalePacketChild.σ ThinScalePacketRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister := fun state => (none,state)
  readRegister := Prod.snd
  writeLabel := .scale
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def thinScalePacketMove (source target : ThinScalePacketPort) (apart : source≠target)
    (delimiter : Option ThinScalePacketSymbol) (insert : ThinScalePacketWord) (again after : ThinScalePacketLabel) :
    StackPrefixMove ThinScalePacketPort ThinScalePacketSymbol ThinScalePacketLabel ThinScalePacketRegister where
  source := source
  destination := target
  apart := apart
  delimiter := delimiter
  insert := insert
  again := again
  after := some after
  initial := thinScalePacketInitial
  record := thinScalePacketRemember
  read := Prod.fst
  read_record _ := rfl

private def thinScalePacketUnpack :=
  thinScalePacketMove 13 10 (by decide) none [] .unpack .next

private def thinScalePacketNext (second : Bool) : ThinScalePacketLabel :=
  if second then thinScalePacketEntry else .endpoint true

private def thinScalePacketEndpoint (second : Bool) :=
  thinScalePacketMove 10 11 (by decide) (some thinScalePacketEnd) [thinScalePacketEnd]
    (.endpoint second) (thinScalePacketNext second)

private def thinScalePacketProgram : ThinScalePacketLabel → ThinScalePacketCode
  | .unpack => thinScalePacketUnpack.code
  | .next => peek 10 (fun _ => thinScalePacketRemember) <|
      branch (fun r => r.1.isSome) (load (fun _ => thinScalePacketInitial) (goto (fun _ => .endpoint false)))
        (load (fun _ => thinScalePacketInitial) halt)
  | .endpoint second => (thinScalePacketEndpoint second).code
  | .scale state => StackIndexEmbedding.statement thinScalePacketSlots
      (thinScalePacketTag.returningStatement .next (ThinScalePacketChild.m state))

/-- Reverse the sample archive into input order, retain each endpoint and re-encode its rank. -/
abbrev steinerUnaryThinScaledSamplePacketsMachine : FinTM2 where
  K := ThinScalePacketPort
  k₀ := 13
  k₁ := 11
  Γ _ := ThinScalePacketSymbol
  Λ := ThinScalePacketLabel
  σ := ThinScalePacketRegister
  main := .unpack
  initialState := thinScalePacketInitial
  m := thinScalePacketProgram

private abbrev ThinScalePacketHost := steinerUnaryThinScaledSamplePacketsMachine
private abbrev ThinScalePacketRun (first last : ThinScalePacketHost.Cfg) (time : ℕ) :=
  EvalsToInTime ThinScalePacketHost.step first (some last) time

private def thinScalePacketTapes (low : Fin 13 → ThinScalePacketWord) (stored : ThinScalePacketWord)
    (port : ThinScalePacketPort) : ThinScalePacketWord :=
  Fin.addCases (m := 13) (n := 1) (motive := fun _ => ThinScalePacketWord) low (fun _ => stored) port

private def thinScalePacketFrame (A B : ℕ) (queue archive stored : ThinScalePacketWord) :
    ThinScalePacketPort → ThinScalePacketWord :=
  thinScalePacketTapes (steinerUnaryThinScaledRankRecordReady A B queue archive).stk stored

private def thinScalePacketCfg (phase : Option ThinScalePacketLabel) (A B : ℕ)
    (queue archive stored : ThinScalePacketWord) : ThinScalePacketHost.Cfg :=
  ⟨phase,thinScalePacketInitial,thinScalePacketFrame A B queue archive stored⟩

def steinerUnaryThinScaledSamplePacketsStart (A B : ℕ) (stored archive : ThinScalePacketWord) : ThinScalePacketHost.Cfg :=
  thinScalePacketCfg (some .unpack) A B [] archive stored

def steinerUnaryThinScaledSamplePacketsHalted (A B : ℕ) (archive : ThinScalePacketWord) : ThinScalePacketHost.Cfg :=
  thinScalePacketCfg none A B [] archive []

theorem steinerUnaryThinScaledSamplePacketsStart_tapes (A B : ℕ) (stored archive : ThinScalePacketWord) :
    (steinerUnaryThinScaledSamplePacketsStart A B stored archive).stk = fun i =>
      if i=7 then List.replicate A (steinerGraphSeedWordSymbol (some true))
      else if i=8 then List.replicate B (steinerGraphSeedWordSymbol (some true))
      else if i=11 then archive else if i=13 then stored else [] := by
  funext port
  fin_cases port <;> rfl

theorem steinerUnaryThinScaledSamplePacketsHalted_tapes (A B : ℕ) (archive : ThinScalePacketWord) :
    (steinerUnaryThinScaledSamplePacketsHalted A B archive).stk =
      (steinerUnaryThinScaledSamplePacketsStart A B [] archive).stk := rfl

private def thinScalePacketKey (n : ℕ) : ThinScalePacketWord := thinScalePacketTallies n++[thinScalePacketEnd]

private theorem thinScalePacketRow {n : ℕ} (arc : Fin n × Fin n) (word : List Bool) :
    encodeSteinerUnaryThinRoundingSample arc word =
      thinScalePacketKey arc.1.val++(thinScalePacketKey arc.2.val++(word.map thinScalePacketBit++[thinScalePacketMark])) := by
  simp only [encodeSteinerUnaryThinRoundingSample,encodeSteinerUnaryCutRowStream,List.map_cons,
    steinerUnaryArcValues,encodeSteinerUnaryArcRows_cons,List.map_nil,List.map_append,List.map_replicate,
    thinScalePacketKey,thinScalePacketTallies,List.append_assoc,List.cons_append]
  rfl

private def thinScalePacketThen {first middle last : ThinScalePacketHost.Cfg} {x y : ℕ}
    (before : ThinScalePacketRun first middle x) (after : ThinScalePacketRun middle last y) : ThinScalePacketRun first last (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ before after

private def thinScalePacketReverse (A B : ℕ) (data archive : ThinScalePacketWord) :
    ThinScalePacketRun (steinerUnaryThinScaledSamplePacketsStart A B data.reverse archive)
      (thinScalePacketCfg (some .next) A B data archive []) (data.length+1) := by
  let first := steinerUnaryThinScaledSamplePacketsStart A B data.reverse archive
  let last := thinScalePacketCfg (some .next) A B data archive []
  have move := thinScalePacketUnpack.runAll (host := thinScalePacketProgram) rfl data.reverse first.stk rfl rfl
  have chart : thinScalePacketUnpack.afterTapes data.reverse [] first.stk = last.stk := by
    change Function.update (Function.update first.stk 10 ([]++data.reverse.reverse++first.stk 10)) 13 [].tail = _
    rw [show first.stk 10=[] from rfl,List.reverse_reverse,List.nil_append,List.append_nil]
    funext port
    fin_cases port <;> rfl
  rw [chart,List.length_reverse] at move
  exact move

private def thinScalePacketOpen (A B : ℕ) (head : ThinScalePacketSymbol) (rest archive : ThinScalePacketWord) :
    ThinScalePacketRun (thinScalePacketCfg (some .next) A B (head::rest) archive [])
      (thinScalePacketCfg (some (.endpoint false)) A B (head::rest) archive []) 1 := ⟨⟨1,rfl⟩,le_rfl⟩

private def thinScalePacketReadKey (A B count : ℕ) (second : Bool) (tail archive : ThinScalePacketWord) :
    ThinScalePacketRun (thinScalePacketCfg (some (.endpoint second)) A B (thinScalePacketKey count++tail) archive [])
      (thinScalePacketCfg (some (thinScalePacketNext second)) A B tail ((thinScalePacketKey count).reverse++archive) [])
      (count+1) := by
  let first := thinScalePacketCfg (some (.endpoint second)) A B (thinScalePacketTallies count++thinScalePacketEnd::tail) archive []
  let last := thinScalePacketCfg (some (thinScalePacketNext second)) A B tail ((thinScalePacketKey count).reverse++archive) []
  let move := thinScalePacketEndpoint second
  have run := move.runUnary (host := thinScalePacketProgram) rfl (thinScalePacketBit true) count (thinScalePacketEnd::tail)
    first.stk rfl rfl rfl
  have tape : move.afterTapes (thinScalePacketTallies count) (thinScalePacketEnd::tail) first.stk=last.stk := by
    unfold last
    simp only [thinScalePacketKey,List.reverse_append,List.reverse_singleton,List.singleton_append]
    funext port
    fin_cases port <;> rfl
  have start : thinScalePacketKey count++tail=thinScalePacketTallies count++thinScalePacketEnd::tail := by
    simp only [thinScalePacketKey,List.append_assoc,List.singleton_append]
  rw [start]
  change move.afterTapes (List.replicate count (thinScalePacketBit true)) (thinScalePacketEnd::tail) first.stk=last.stk at tape
  rw [tape] at run
  exact run

private theorem thinScalePacketMounted (low : Fin 13 → ThinScalePacketWord) :
    StackIndexEmbedding.tapesAt thinScalePacketSlots low (fun _ => [])=thinScalePacketTapes low [] := by
  funext port
  refine Fin.addCases (m := 13) (n := 1) ?_ ?_ port
  · intro i
    change StackIndexEmbedding.tapesAt thinScalePacketSlots _ _ (thinScalePacketSlots i)=_
    rw [StackIndexEmbedding.tapesAt_image]
    simp only [thinScalePacketTapes,Fin.addCases_left]
  · intro j
    rw [StackIndexEmbedding.tapesAt_extra]
    · simp only [thinScalePacketTapes,Fin.addCases_right]
    · intro i same
      have vals := congrArg (fun k : Fin 14 => k.val) same
      change i.val=13+j.val at vals
      omega

private noncomputable def thinScalePacketRank (word : List Bool) (A B rankBound factorBound : ℕ)
    (tail archive : ThinScalePacketWord) (rankFits : binaryWordValue word≤rankBound)
    (denominatorFits : A≤factorBound) (numeratorFits : B≤factorBound) :
    let q := B*binaryWordValue word/A
    ThinScalePacketRun (thinScalePacketCfg (some thinScalePacketEntry) A B (word.map thinScalePacketBit++thinScalePacketMark::tail) archive [])
      (thinScalePacketCfg (some .next) A B tail (steinerThinScaledRankRecordAppend q archive) [])
      (6*word.length+13*(factorBound*rankBound)+8*rankBound+12*factorBound+35) := by
  let first := steinerUnaryThinScaledRankRecordStart word A B tail archive
  let last := steinerUnaryThinScaledRankRecordHalted (binaryWordValue word) A B tail archive
  have run := StackIndexEmbedding.mountedReturn_run thinScalePacketSlots thinScalePacketTag .next
    (fun _ => []) (base := ThinScalePacketChild.m) (host := thinScalePacketProgram) (fun _ => rfl)
    (steinerUnaryThinScaledRankRecordMachine_bounded word A B rankBound factorBound tail archive
      rankFits denominatorFits numeratorFits)
  change ThinScalePacketRun
    ⟨some thinScalePacketEntry,thinScalePacketInitial,StackIndexEmbedding.tapesAt thinScalePacketSlots
      (fun i => (first.stk i).map id) (fun _ => [])⟩
    ⟨some .next,thinScalePacketInitial,StackIndexEmbedding.tapesAt thinScalePacketSlots
      (fun i => (last.stk i).map id) (fun _ => [])⟩ _ at run
  simp only [List.map_id,thinScalePacketMounted,last,steinerUnaryThinScaledRankRecordHalted_tapes] at run
  exact run

private def thinScalePacketRecordClock (n width rankBound factorBound : ℕ) : ℕ :=
  2*n+6*width+13*(factorBound*rankBound)+8*rankBound+12*factorBound+36

private noncomputable def thinScalePacketRecord {n : ℕ} (row : BinaryThinThresholdRow n)
    (A B width rankBound factorBound : ℕ) (tail archive : ThinScalePacketWord)
    (digitFits : row.sample.length≤width) (rankFits : binaryWordValue row.sample≤rankBound)
    (denominatorFits : A≤factorBound) (numeratorFits : B≤factorBound) :
    let rescaled := (B*binaryWordValue row.sample/A).bits
    ThinScalePacketRun
      (thinScalePacketCfg (some .next) A B (encodeSteinerUnaryThinRoundingSample row.arc row.sample++tail) archive [])
      (thinScalePacketCfg (some .next) A B tail ((encodeSteinerUnaryThinRoundingSample row.arc rescaled).reverse++archive) [])
      (thinScalePacketRecordClock n width rankBound factorBound) := by
  intro rescaled
  let first := thinScalePacketKey row.arc.1.val
  let second := thinScalePacketKey row.arc.2.val
  let rank := row.sample.map thinScalePacketBit++thinScalePacketMark::tail
  let afterFirst := first.reverse++archive
  let afterSecond := second.reverse++afterFirst
  have openRecord : ThinScalePacketRun (thinScalePacketCfg (some .next) A B (first++(second++rank)) archive [])
      (thinScalePacketCfg (some (.endpoint false)) A B (first++(second++rank)) archive []) 1 := by
    cases shape : first++(second++rank) with
    | nil =>
      have length := congrArg List.length shape
      simp only [first,thinScalePacketKey,List.length_append,List.length_cons,List.length_nil] at length
      omega
    | cons head rest => exact thinScalePacketOpen A B head rest archive
  have firstKey := thinScalePacketReadKey A B row.arc.1.val false (second++rank) archive
  have secondKey := thinScalePacketReadKey A B row.arc.2.val true rank afterFirst
  have scaled := thinScalePacketRank row.sample A B rankBound factorBound tail afterSecond
    rankFits denominatorFits numeratorFits
  have run := thinScalePacketThen (thinScalePacketThen (thinScalePacketThen openRecord firstKey) secondKey) scaled
  have input : encodeSteinerUnaryThinRoundingSample row.arc row.sample++tail=first++(second++rank) := by
    rw [thinScalePacketRow]
    simp only [first,second,rank,List.append_assoc,List.singleton_append]
  have output : steinerThinScaledRankRecordAppend (B*binaryWordValue row.sample/A) afterSecond =
      (encodeSteinerUnaryThinRoundingSample row.arc rescaled).reverse++archive := by
    rw [thinScalePacketRow]
    simp only [steinerThinScaledRankRecordAppend,first,second,afterFirst,afterSecond,List.reverse_append,
      List.reverse_singleton,List.append_assoc,List.cons_append]
    rfl
  rw [input,← output]
  refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
  have source := row.arc.1.isLt
  have target := row.arc.2.isLt
  unfold thinScalePacketRecordClock
  omega

private theorem thinScalePacketRescaleCons {n : ℕ} (A B : ℕ) (row : BinaryThinThresholdRow n)
    (rest : List (BinaryThinThresholdRow n)) :
    steinerThinRescaleThresholdRows A B (row::rest) =
      {row with sample := (B*binaryWordValue row.sample/A).bits}::steinerThinRescaleThresholdRows A B rest := rfl

private noncomputable def thinScalePacketLoop {n : ℕ} (rows : List (BinaryThinThresholdRow n))
    (A B width rankBound factorBound : ℕ) (archive : ThinScalePacketWord)
    (digitFits : ∀ row ∈ rows, row.sample.length≤width) (rankFits : ∀ row ∈ rows, binaryWordValue row.sample≤rankBound)
    (denominatorFits : A≤factorBound) (numeratorFits : B≤factorBound) :
    ThinScalePacketRun (thinScalePacketCfg (some .next) A B (encodeSteinerUnaryThinRoundingSampleStream rows) archive [])
      (steinerUnaryThinScaledSamplePacketsHalted A B
        ((encodeSteinerUnaryThinRoundingSampleStream (steinerThinRescaleThresholdRows A B rows)).reverse++archive))
      (rows.length*thinScalePacketRecordClock n width rankBound factorBound+1) := by
  induction rows generalizing archive with
  | nil =>
    simp only [List.length_nil,Nat.zero_mul,Nat.zero_add]
    exact ⟨⟨1,rfl⟩,le_rfl⟩
  | cons row rest ih =>
    let rescaled := (B*binaryWordValue row.sample/A).bits
    let extended := (encodeSteinerUnaryThinRoundingSample row.arc rescaled).reverse++archive
    have first := thinScalePacketRecord row A B width rankBound factorBound
      (encodeSteinerUnaryThinRoundingSampleStream rest) archive
      (digitFits row List.mem_cons_self) (rankFits row List.mem_cons_self) denominatorFits numeratorFits
    have remaining := ih extended (fun next present => digitFits next (List.mem_cons_of_mem row present))
      (fun next present => rankFits next (List.mem_cons_of_mem row present))
    have run := thinScalePacketThen first remaining
    have result : (encodeSteinerUnaryThinRoundingSampleStream (steinerThinRescaleThresholdRows A B (row::rest))).reverse++archive =
        (encodeSteinerUnaryThinRoundingSampleStream (steinerThinRescaleThresholdRows A B rest)).reverse++extended := by
      simp only [thinScalePacketRescaleCons,encodeSteinerUnaryThinRoundingSampleStream,List.flatMap_cons,
        List.reverse_append,List.append_assoc,extended,rescaled]
    rw [result,List.length_cons,Nat.succ_mul]
    convert run using 1 <;> first | rfl | omega

/-- Transform every supplied sample rank and preserve the ordered arc keys and both factors.
The output prepends the complete reversed stream of rescaled records to the old archive. -/
noncomputable def steinerUnaryThinScaledSamplePacketsMachine_run {n : ℕ} (rows : List (BinaryThinThresholdRow n))
    (A B width rankBound factorBound : ℕ) (archive : ThinScalePacketWord)
    (digitFits : ∀ row ∈ rows, row.sample.length≤width) (rankFits : ∀ row ∈ rows, binaryWordValue row.sample≤rankBound)
    (denominatorFits : A≤factorBound) (numeratorFits : B≤factorBound) :
    let stream := encodeSteinerUnaryThinRoundingSampleStream rows
    ThinScalePacketRun (steinerUnaryThinScaledSamplePacketsStart A B stream.reverse archive)
      (steinerUnaryThinScaledSamplePacketsHalted A B
        ((encodeSteinerUnaryThinRoundingSampleStream (steinerThinRescaleThresholdRows A B rows)).reverse++archive))
      (stream.length+rows.length*(2*n+6*width+13*(factorBound*rankBound)+8*rankBound+12*factorBound+36)+2) := by
  intro stream
  have prepare := thinScalePacketReverse A B stream archive
  have process := thinScalePacketLoop rows A B width rankBound factorBound archive digitFits rankFits
    denominatorFits numeratorFits
  have run := thinScalePacketThen prepare process
  unfold thinScalePacketRecordClock at run
  convert run using 1
  omega

end OnlineReachabilityPreservers
