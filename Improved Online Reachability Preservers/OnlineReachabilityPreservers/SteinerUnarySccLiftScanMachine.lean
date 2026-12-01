import OnlineReachabilityPreservers.SteinerUnarySccLiftUpdateMachine

/-! Scan a chronological SCC crossing stream to find the exact lift representative. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev SccLiftScanArc (n : ℕ) := Fin n × Fin n
private abbrev SccLiftScanRecord (n : ℕ) := SccLiftScanArc n × SccLiftScanArc n
private abbrev SccLiftScanSymbol := SteinerGraphSeedStartSymbol
private abbrev SccLiftScanWord := List SccLiftScanSymbol
private abbrev SccLiftScanUpdate := steinerUnarySccLiftUpdateMachine
private def sccLiftScanDivider : SccLiftScanSymbol := steinerGraphSeedEarlyDivider
private def sccLiftScanTally : SccLiftScanSymbol := steinerGraphSeedWordSymbol (some true)
private def sccLiftScanEnd : SccLiftScanSymbol := steinerGraphSeedWordSymbol none
private def sccLiftScanKey (rank : ℕ) : SccLiftScanWord := List.replicate rank sccLiftScanTally++[sccLiftScanEnd]

private instance : DecidableEq SccLiftScanSymbol :=
  inferInstanceAs (DecidableEq (Unit ⊕ (Bool ⊕ (Bool ⊕ Option Bool))))
private instance : Fintype SccLiftScanSymbol := SccLiftScanUpdate.Γk₀Fin
private instance : Fintype SccLiftScanUpdate.Λ := SccLiftScanUpdate.ΛFin
private instance : Fintype SccLiftScanUpdate.σ := SccLiftScanUpdate.σFin

private inductive SccLiftScanLabel where
  | next
  | update (state : SccLiftScanUpdate.Λ)
  deriving Fintype

private abbrev SccLiftScanRegister := Option SccLiftScanSymbol × SccLiftScanUpdate.σ
private abbrev SccLiftScanCode := StackMachineTag.Program (Fin 17) SccLiftScanSymbol SccLiftScanLabel SccLiftScanRegister
private def sccLiftScanInitial : SccLiftScanRegister := (none,SccLiftScanUpdate.initialState)
private def sccLiftScanTag : StackMachineTag SccLiftScanSymbol SccLiftScanSymbol
    SccLiftScanUpdate.Λ SccLiftScanLabel SccLiftScanUpdate.σ SccLiftScanRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister r := (none,r)
  readRegister := Prod.snd
  writeLabel := .update
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def sccLiftScanProgram : SccLiftScanLabel → SccLiftScanCode
  | .next => peek 0 (fun _ seen => (seen,SccLiftScanUpdate.initialState)) <|
      branch (fun r => decide (r.1=some sccLiftScanDivider))
        (pop 0 (fun _ _ => sccLiftScanInitial) halt)
        (load (fun _ => sccLiftScanInitial) (goto fun _ => .update SccLiftScanUpdate.main))
  | .update state => sccLiftScanTag.returningStatement .next (SccLiftScanUpdate.m state)

/-- Scan records on tape zero using the reversed query on one and optional representative on sixteen. -/
abbrev steinerUnarySccLiftScanMachine : FinTM2 where
  K := Fin 17
  k₀ := 0
  k₁ := 16
  Γ _ := SccLiftScanSymbol
  Λ := SccLiftScanLabel
  σ := SccLiftScanRegister
  main := .next
  initialState := sccLiftScanInitial
  m := sccLiftScanProgram

private abbrev SccLiftScanHost := steinerUnarySccLiftScanMachine
private abbrev SccLiftScanTapes := Fin 17 → SccLiftScanWord
private def sccLiftScanTapes (stream query best : SccLiftScanWord) : SccLiftScanTapes :=
  fun i => if i=0 then stream else if i=1 then query else if i=16 then best else []
private def sccLiftScanCfg (label : Option SccLiftScanLabel) (stream query best : SccLiftScanWord) : SccLiftScanHost.Cfg :=
  ⟨label,sccLiftScanInitial,sccLiftScanTapes stream query best⟩
private abbrev SccLiftScanRun (first last : SccLiftScanHost.Cfg) (ticks : ℕ) :=
  EvalsToInTime SccLiftScanHost.step first (some last) ticks

/-- Start scanning the exact chronological crossing word. -/
def steinerUnarySccLiftScanStart (stream query best : SccLiftScanWord) : steinerUnarySccLiftScanMachine.Cfg :=
  sccLiftScanCfg (some .next) stream query best

/-- Return the representative, original query, and suffix after the terminal divider. -/
def steinerUnarySccLiftScanHalted (suffix query best : SccLiftScanWord) : steinerUnarySccLiftScanMachine.Cfg :=
  sccLiftScanCfg none suffix query best

private def sccLiftScanOne {first last : SccLiftScanHost.Cfg} (step : SccLiftScanHost.step first = some last) :
    SccLiftScanRun first last 1 := ⟨⟨1,step⟩,le_rfl⟩
private def sccLiftScanThen {first middle last : SccLiftScanHost.Cfg} {x y : ℕ}
    (before : SccLiftScanRun first middle x) (after : SccLiftScanRun middle last y) : SccLiftScanRun first last (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ before after

private theorem sccLiftScanSetStream (stream query best word : SccLiftScanWord) :
    Function.update (sccLiftScanTapes stream query best) 0 word = sccLiftScanTapes word query best := by
  funext port
  by_cases equal : port=0
  · subst port
    rfl
  · simp [sccLiftScanTapes,equal]

private theorem sccLiftScanRecord_shape {n : ℕ} (row : SccLiftScanRecord n) (suffix : SccLiftScanWord) :
    encodeSteinerUnarySccLiftRecord row suffix =
      sccLiftScanKey row.1.1.val++(sccLiftScanKey row.1.2.val++
        (sccLiftScanKey row.2.1.val++(sccLiftScanKey row.2.2.val++suffix))) := by
  simp only [encodeSteinerUnarySccLiftRecord,encodeSteinerUnarySccProjectionRecords,List.flatMap_cons,List.flatMap_nil,
    encodeSteinerUnaryCutRowStream,List.map_cons,steinerUnaryArcValues,encodeSteinerUnaryArcRows_cons,
    show encodeSteinerUnaryArcRows [] = [] by rfl,List.map_append,List.map_replicate,List.map_nil,
    List.append_nil,sccLiftScanKey,sccLiftScanTally,sccLiftScanEnd,List.append_assoc,List.cons_append,List.nil_append]

private theorem sccLiftScanRecord_head {n : ℕ} (row : SccLiftScanRecord n) (suffix : SccLiftScanWord) :
    decide ((encodeSteinerUnarySccLiftRecord row suffix).head? = some sccLiftScanDivider) = false := by
  rw [sccLiftScanRecord_shape]
  generalize row.1.1.val = rank
  cases rank <;> rfl

private def sccLiftScanNextRun {n : ℕ} (row : SccLiftScanRecord n) (suffix query best : SccLiftScanWord) :
    let stream := encodeSteinerUnarySccLiftRecord row suffix
    SccLiftScanRun (steinerUnarySccLiftScanStart stream query best)
      (sccLiftScanCfg (some (.update SccLiftScanUpdate.main)) stream query best) 1 := by
  intro stream
  apply sccLiftScanOne
  change some (TM2.stepAux (sccLiftScanProgram .next) sccLiftScanInitial (sccLiftScanTapes stream query best)) = _
  have read : decide (stream.head? = some sccLiftScanDivider) = false := sccLiftScanRecord_head row suffix
  simp only [sccLiftScanProgram,TM2.stepAux,show sccLiftScanTapes stream query best 0 = stream by rfl,
    read,Bool.cond_false]
  rfl

private def sccLiftScanFinishRun (suffix query best : SccLiftScanWord) :
    SccLiftScanRun (steinerUnarySccLiftScanStart (sccLiftScanDivider::suffix) query best)
      (steinerUnarySccLiftScanHalted suffix query best) 1 := by
  apply sccLiftScanOne
  change some (⟨none,sccLiftScanInitial,
    Function.update (sccLiftScanTapes (sccLiftScanDivider::suffix) query best) 0 suffix⟩ : SccLiftScanHost.Cfg) = _
  rw [sccLiftScanSetStream]
  rfl

private def sccLiftScanArchive {n : ℕ} (key : SccLiftScanArc n) : SccLiftScanWord :=
  (encodeSteinerUnaryCutRowStream [key]).reverse

private noncomputable def sccLiftScanUpdateRun {n : ℕ} (row : SccLiftScanRecord n) (key : SccLiftScanArc n)
    (previous : Option (SccLiftScanArc n)) (suffix : SccLiftScanWord) :
    let query := sccLiftScanArchive key
    let best := encodeSteinerUnarySccLiftBest previous
    let span := (encodeSteinerUnarySccLiftRecord row []).length+query.length+best.length
    SccLiftScanRun
      (sccLiftScanCfg (some (.update SccLiftScanUpdate.main)) (encodeSteinerUnarySccLiftRecord row suffix) query best)
      (steinerUnarySccLiftScanStart suffix query (encodeSteinerUnarySccLiftBest (steinerUnarySccLiftChoose key row previous)))
      (steinerUnarySccLiftUpdateClock.eval span) := by
  intro query best span
  let stream := encodeSteinerUnarySccLiftRecord row suffix
  let result := encodeSteinerUnarySccLiftBest (steinerUnarySccLiftChoose key row previous)
  let mounted := sccLiftScanTag.returningConfiguration (K := Fin 17) .next
  let first := steinerUnarySccLiftUpdateStart stream query best
  let last := steinerUnarySccLiftUpdateHalted suffix query result
  have native := sccLiftScanTag.evaluationReturning .next (base := SccLiftScanUpdate.m)
    (host := sccLiftScanProgram) (fun _ => rfl) (steinerUnarySccLiftUpdateMachine_run row key previous suffix)
  have entered : mounted first =
      sccLiftScanCfg (some (.update SccLiftScanUpdate.main)) stream query best := by
    apply congrArg (fun tapes : SccLiftScanTapes =>
      (⟨some (.update SccLiftScanUpdate.main),sccLiftScanInitial,tapes⟩ : SccLiftScanHost.Cfg))
    funext port
    change (first.stk port).map id = sccLiftScanTapes stream query best port
    rw [List.map_id]
    fin_cases port <;> rfl
  have returned : mounted last = steinerUnarySccLiftScanStart suffix query result := by
    apply congrArg (fun tapes : SccLiftScanTapes => (⟨some .next,sccLiftScanInitial,tapes⟩ : SccLiftScanHost.Cfg))
    funext port
    change (last.stk port).map id = sccLiftScanTapes suffix query result port
    rw [List.map_id]
    fin_cases port <;> rfl
  change SccLiftScanRun (mounted first) (mounted last) (steinerUnarySccLiftUpdateClock.eval span) at native
  rw [entered,returned] at native
  exact native

private theorem sccLiftScanCons_length {n : ℕ} (row : SccLiftScanRecord n) (rows : List (SccLiftScanRecord n)) :
    (encodeSteinerUnarySccProjectionRecords (row::rows)).length =
      (encodeSteinerUnarySccLiftRecord row []).length+(encodeSteinerUnarySccProjectionRecords rows).length := by
  simp only [encodeSteinerUnarySccProjectionRecords,encodeSteinerUnarySccLiftRecord,List.flatMap_cons,
    List.flatMap_nil,List.append_nil,List.length_append]

private theorem sccLiftScanCount_le {n : ℕ} (rows : List (SccLiftScanRecord n)) :
    rows.length ≤ (encodeSteinerUnarySccProjectionRecords rows).length := by
  induction rows with
  | nil => rfl
  | cons row rest known =>
    have positive : 1 ≤ (encodeSteinerUnarySccLiftRecord row []).length := by
      rw [sccLiftScanRecord_shape]
      simp only [sccLiftScanKey,List.length_append,List.length_replicate,List.length_cons,List.length_nil]
      omega
    rw [sccLiftScanCons_length]
    simp only [List.length_cons]
    omega

private theorem sccLiftScanBest_le {n : ℕ} (row : SccLiftScanRecord n) (key : SccLiftScanArc n)
    (previous : Option (SccLiftScanArc n)) :
    (encodeSteinerUnarySccLiftBest (steinerUnarySccLiftChoose key row previous)).length ≤
      (encodeSteinerUnarySccLiftBest previous).length+(encodeSteinerUnarySccLiftRecord row []).length := by
  have recordBound : (encodeSteinerUnarySccLiftBest (some row.1)).length ≤
      (encodeSteinerUnarySccLiftRecord row []).length := by
    change ((encodeSteinerUnaryCutRowStream [row.1]).reverse).length ≤ _
    simp only [List.length_reverse,encodeSteinerUnarySccLiftRecord,encodeSteinerUnarySccProjectionRecords,
      List.flatMap_cons,List.flatMap_nil,List.append_nil,List.length_append]
    omega
  have take : (encodeSteinerUnarySccLiftBest (some row.1)).length ≤
      (encodeSteinerUnarySccLiftBest previous).length+(encodeSteinerUnarySccLiftRecord row []).length :=
    recordBound.trans (Nat.le_add_left _ _)
  by_cases matched : row.2=key
  · cases previous with
    | none => simpa [steinerUnarySccLiftChoose,matched] using take
    | some prior =>
      by_cases earlier : toLex row.1 < toLex prior
      · simpa [steinerUnarySccLiftChoose,matched,earlier] using take
      · simp [steinerUnarySccLiftChoose,matched,earlier]
  · simp [steinerUnarySccLiftChoose,matched]

private def sccLiftScanWidth {n : ℕ} (rows : List (SccLiftScanRecord n)) (key : SccLiftScanArc n)
    (previous : Option (SccLiftScanArc n)) : ℕ :=
  (encodeSteinerUnarySccProjectionRecords rows).length+(sccLiftScanArchive key).length+
    (encodeSteinerUnarySccLiftBest previous).length

private theorem sccLiftScanWidth_le {n : ℕ} (row : SccLiftScanRecord n) (rows : List (SccLiftScanRecord n))
    (key : SccLiftScanArc n) (previous : Option (SccLiftScanArc n)) :
    sccLiftScanWidth rows key (steinerUnarySccLiftChoose key row previous) ≤
      sccLiftScanWidth (row::rows) key previous := by
  have limited := sccLiftScanBest_le row key previous
  simp only [sccLiftScanWidth,sccLiftScanCons_length]
  omega

private noncomputable def sccLiftScanLoop {n : ℕ} (rows : List (SccLiftScanRecord n)) (key : SccLiftScanArc n)
    (previous : Option (SccLiftScanArc n)) (suffix : SccLiftScanWord) :
    let stream := encodeSteinerUnarySccCrossingStream rows suffix
    let query := sccLiftScanArchive key
    let best := encodeSteinerUnarySccLiftBest previous
    let result := encodeSteinerUnarySccLiftBest (rows.foldl (fun last row => steinerUnarySccLiftChoose key row last) previous)
    let width := sccLiftScanWidth rows key previous
    SccLiftScanRun (steinerUnarySccLiftScanStart stream query best)
      (steinerUnarySccLiftScanHalted suffix query result) ((26*width+48)*rows.length+1) := by
  induction rows generalizing previous with
  | nil =>
    exact sccLiftScanFinishRun suffix (sccLiftScanArchive key) (encodeSteinerUnarySccLiftBest previous)
  | cons row rest ih =>
    intro stream query best result width
    let remaining := encodeSteinerUnarySccCrossingStream rest suffix
    let updated := steinerUnarySccLiftChoose key row previous
    let frame := encodeSteinerUnarySccLiftRecord row remaining
    have input : stream = frame := steinerUnarySccLiftRecord_stream_cons row rest suffix
    have gate := sccLiftScanNextRun row remaining query best
    have update := sccLiftScanUpdateRun row key previous remaining
    have head := sccLiftScanThen gate update
    have tail := ih updated
    have run := sccLiftScanThen head tail
    change SccLiftScanRun (steinerUnarySccLiftScanStart frame query best)
      (steinerUnarySccLiftScanHalted suffix query result) _ at run
    rw [← input] at run
    let perRecord := 26*width+48
    let span := (encodeSteinerUnarySccLiftRecord row []).length+query.length+best.length
    have headFits : 1+steinerUnarySccLiftUpdateClock.eval span ≤ perRecord := by
      simp only [perRecord,width,sccLiftScanWidth,sccLiftScanCons_length,span,query,best,
        steinerUnarySccLiftUpdateClock,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_C]
      omega
    have nextWidth : 26*sccLiftScanWidth rest key updated+48 ≤ perRecord := by
      have limited := sccLiftScanWidth_le row rest key previous
      dsimp [perRecord,width,updated]
      omega
    have tailFits : (26*sccLiftScanWidth rest key updated+48)*rest.length+1 ≤ perRecord*rest.length+1 :=
      Nat.add_le_add_right (Nat.mul_le_mul_right _ nextWidth) _
    refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
    calc
      _ ≤ perRecord+(perRecord*rest.length+1) := Nat.add_le_add headFits tailFits
      _ = (26*width+48)*(row::rest).length+1 := by
        simp only [perRecord,List.length_cons,Nat.mul_succ]
        omega

/-- One representative update per record gives a quadratic bound in the active input. -/
noncomputable def steinerUnarySccLiftScanClock : Polynomial ℕ :=
  Polynomial.C 26*Polynomial.X^2+Polynomial.C 48*Polynomial.X+Polynomial.C 1

/-- Return the exact least representative from the supplied chronological archive. -/
noncomputable def steinerUnarySccLiftScanMachine_run {n : ℕ} (rows : List (SccLiftScanRecord n)) (key : SccLiftScanArc n)
    (suffix : SccLiftScanWord) :
    let query := sccLiftScanArchive key
    let width := (encodeSteinerUnarySccProjectionRecords rows).length+query.length
    SccLiftScanRun (steinerUnarySccLiftScanStart (encodeSteinerUnarySccCrossingStream rows suffix) query [])
      (steinerUnarySccLiftScanHalted suffix query (encodeSteinerUnarySccLiftBest (steinerUnarySccLiftRepresentative key rows)))
      (steinerUnarySccLiftScanClock.eval width) := by
  intro query width
  have loop := sccLiftScanLoop rows key none suffix
  change SccLiftScanRun (steinerUnarySccLiftScanStart (encodeSteinerUnarySccCrossingStream rows suffix) query [])
    (steinerUnarySccLiftScanHalted suffix query
      (encodeSteinerUnarySccLiftBest (rows.foldl (fun last row => steinerUnarySccLiftChoose key row last) none)))
    ((26*width+48)*rows.length+1) at loop
  rw [steinerUnarySccLiftRepresentative_forward_fold] at loop
  have count : rows.length ≤ width := (sccLiftScanCount_le rows).trans (Nat.le_add_right _ _)
  refine ⟨loop.toEvalsTo,loop.steps_le_m.trans ?_⟩
  calc
    _ ≤ (26*width+48)*width+1 := Nat.add_le_add_right (Nat.mul_le_mul_left _ count) _
    _ = _ := by
      simp only [steinerUnarySccLiftScanClock,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,
        Polynomial.eval_X,Polynomial.eval_C]
      ring

end OnlineReachabilityPreservers
