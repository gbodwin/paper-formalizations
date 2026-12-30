import OnlineReachabilityPreservers.SteinerUnarySccLiftQueryStepMachine

/-! Lift an entire list of selected quotient edges from one shared crossing archive. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev SccLiftBatchArc (n : ℕ) := Fin n × Fin n
private abbrev SccLiftBatchRecord (n : ℕ) := SccLiftBatchArc n × SccLiftBatchArc n
private abbrev SccLiftBatchSymbol := SteinerGraphSeedStartSymbol
private abbrev SccLiftBatchWord := List SccLiftBatchSymbol
private abbrev SccLiftBatchStep := steinerUnarySccLiftQueryStepMachine
private def sccLiftBatchDivider : SccLiftBatchSymbol := steinerGraphSeedEarlyDivider

/-- The selected directed rows precede a terminal divider and any following data. -/
def encodeSteinerUnarySccLiftQueries {n : ℕ} (keys : List (SccLiftBatchArc n)) (suffix : SccLiftBatchWord) :
    SccLiftBatchWord := encodeSteinerUnaryCutRowStream keys++sccLiftBatchDivider::suffix

private theorem sccLiftBatchRows_append {n : ℕ} (a b : List (SccLiftBatchArc n)) :
    encodeSteinerUnaryCutRowStream (a++b) = encodeSteinerUnaryCutRowStream a++encodeSteinerUnaryCutRowStream b := by
  simp only [encodeSteinerUnaryCutRowStream,List.map_append,encodeSteinerUnaryArcRows_append]

private theorem sccLiftBatchQuery_cons {n : ℕ} (key : SccLiftBatchArc n) (keys : List (SccLiftBatchArc n))
    (suffix : SccLiftBatchWord) :
    encodeSteinerUnarySccLiftQueries (key::keys) suffix =
      encodeSteinerUnarySccLiftQueryStep key (encodeSteinerUnarySccLiftQueries keys suffix) := by
  have same : encodeSteinerUnaryCutRowStream (key::keys) =
      encodeSteinerUnaryCutRowStream [key]++encodeSteinerUnaryCutRowStream keys := sccLiftBatchRows_append [key] keys
  simp only [encodeSteinerUnarySccLiftQueries,encodeSteinerUnarySccLiftQueryStep,same,List.append_assoc]

private instance : DecidableEq SccLiftBatchSymbol :=
  inferInstanceAs (DecidableEq (Unit ⊕ (Bool ⊕ (Bool ⊕ Option Bool))))
private instance : Fintype SccLiftBatchSymbol := SccLiftBatchStep.Γk₀Fin
private instance : Fintype SccLiftBatchStep.Λ := SccLiftBatchStep.ΛFin
private instance : Fintype SccLiftBatchStep.σ := SccLiftBatchStep.σFin

private inductive SccLiftBatchLabel where
  | next
  | step (state : SccLiftBatchStep.Λ)
  | emit
  deriving Fintype

private abbrev SccLiftBatchRegister := Option SccLiftBatchSymbol × SccLiftBatchStep.σ
private abbrev SccLiftBatchCode :=
  StackMachineTag.Program (Fin 20) SccLiftBatchSymbol SccLiftBatchLabel SccLiftBatchRegister
private def sccLiftBatchInitial : SccLiftBatchRegister := (none,SccLiftBatchStep.initialState)
private def sccLiftBatchRecordSymbol (seen : Option SccLiftBatchSymbol) : SccLiftBatchRegister :=
  (seen,SccLiftBatchStep.initialState)
private def sccLiftBatchTag : StackMachineTag SccLiftBatchSymbol SccLiftBatchSymbol
    SccLiftBatchStep.Λ SccLiftBatchLabel SccLiftBatchStep.σ SccLiftBatchRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister r := (none,r)
  readRegister := Prod.snd
  writeLabel := .step
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def sccLiftBatchEmit : StackPrefixMove (Fin 20) SccLiftBatchSymbol SccLiftBatchLabel SccLiftBatchRegister where
  source := 19
  destination := 16
  apart := by decide
  delimiter := none
  insert := []
  again := .emit
  after := none
  initial := sccLiftBatchInitial
  record := sccLiftBatchRecordSymbol
  read := Prod.fst
  read_record _ := rfl

private def sccLiftBatchProgram : SccLiftBatchLabel → SccLiftBatchCode
  | .next => peek 18 (fun _ value => sccLiftBatchRecordSymbol value) <|
      branch (fun r => decide (r.1=some sccLiftBatchDivider))
        (pop 18 (fun _ _ => sccLiftBatchInitial) (goto fun _ => .emit))
        (load (fun _ => sccLiftBatchInitial) (goto fun _ => .step SccLiftBatchStep.main))
  | .step state => sccLiftBatchTag.returningStatement .next (SccLiftBatchStep.m state)
  | .emit => sccLiftBatchEmit.code

/-- Lift every queued quotient row while keeping the original crossing archive intact. -/
abbrev steinerUnarySccLiftBatchMachine : FinTM2 where
  K := Fin 20
  k₀ := 18
  k₁ := 16
  Γ _ := SccLiftBatchSymbol
  Λ := SccLiftBatchLabel
  σ := SccLiftBatchRegister
  main := .next
  initialState := sccLiftBatchInitial
  m := sccLiftBatchProgram

private abbrev SccLiftBatchHost := steinerUnarySccLiftBatchMachine
private abbrev SccLiftBatchTapes := Fin 20 → SccLiftBatchWord
private def sccLiftBatchTapes (archive queue reversed output : SccLiftBatchWord) : SccLiftBatchTapes :=
  fun port => if port=16 then output else if port=17 then archive else if port=18 then queue
    else if port=19 then reversed else []
private def sccLiftBatchCfg (label : Option SccLiftBatchLabel) (archive queue reversed output : SccLiftBatchWord) :
    SccLiftBatchHost.Cfg :=
  ⟨label,sccLiftBatchInitial,sccLiftBatchTapes archive queue reversed output⟩
private abbrev SccLiftBatchRun (first last : SccLiftBatchHost.Cfg) (ticks : ℕ) :=
  EvalsToInTime SccLiftBatchHost.step first (some last) ticks

/-- Start with the shared archive on seventeen and queued rows on eighteen. -/
def steinerUnarySccLiftBatchStart (archive queue : SccLiftBatchWord) : steinerUnarySccLiftBatchMachine.Cfg :=
  sccLiftBatchCfg (some .next) archive queue [] []

/-- Return the original rows in query order and keep the archive and following data. -/
def steinerUnarySccLiftBatchHalted (archive suffix output : SccLiftBatchWord) : steinerUnarySccLiftBatchMachine.Cfg :=
  sccLiftBatchCfg none archive suffix [] output

private def sccLiftBatchOne {first last : SccLiftBatchHost.Cfg} (step : SccLiftBatchHost.step first = some last) :
    SccLiftBatchRun first last 1 := ⟨⟨1,step⟩,le_rfl⟩
private def sccLiftBatchThen {first middle last : SccLiftBatchHost.Cfg} {x y : ℕ}
    (before : SccLiftBatchRun first middle x) (after : SccLiftBatchRun middle last y) :
    SccLiftBatchRun first last (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ before after

private theorem sccLiftBatchSetQueue (archive queue reversed output word : SccLiftBatchWord) :
    Function.update (sccLiftBatchTapes archive queue reversed output) 18 word =
      sccLiftBatchTapes archive word reversed output := by
  funext port
  by_cases atQueue : port=18
  · subst port
    rfl
  · simp [sccLiftBatchTapes,atQueue]

private theorem sccLiftBatchSetOutput (archive queue reversed output word : SccLiftBatchWord) :
    Function.update (sccLiftBatchTapes archive queue reversed output) 16 word =
      sccLiftBatchTapes archive queue reversed word := by
  funext port
  by_cases atOutput : port=16
  · subst port
    rfl
  · simp [sccLiftBatchTapes,atOutput]

private theorem sccLiftBatchSetReversed (archive queue reversed output word : SccLiftBatchWord) :
    Function.update (sccLiftBatchTapes archive queue reversed output) 19 word =
      sccLiftBatchTapes archive queue word output := by
  funext port
  by_cases atReversed : port=19
  · subst port
    rfl
  · simp [sccLiftBatchTapes,atReversed]

private def sccLiftBatchNextRun {n : ℕ} (key : SccLiftBatchArc n) (suffix archive reversed : SccLiftBatchWord) :
    let queue := encodeSteinerUnarySccLiftQueryStep key suffix
    SccLiftBatchRun (sccLiftBatchCfg (some .next) archive queue reversed [])
      (sccLiftBatchCfg (some (.step SccLiftBatchStep.main)) archive queue reversed []) 1 := by
  intro queue
  apply sccLiftBatchOne
  change some (TM2.stepAux (sccLiftBatchProgram .next) sccLiftBatchInitial (sccLiftBatchTapes archive queue reversed [])) = _
  have active : sccLiftBatchTapes archive queue reversed [] 18 = queue := rfl
  have live : decide (queue.head? = some sccLiftBatchDivider) = false :=
    steinerUnarySccLiftQueryStep_head key suffix
  simp only [sccLiftBatchProgram,TM2.stepAux,active,live,Bool.cond_false,sccLiftBatchRecordSymbol]
  rfl

private def sccLiftBatchDividerRun (archive suffix reversed : SccLiftBatchWord) :
    SccLiftBatchRun (sccLiftBatchCfg (some .next) archive (sccLiftBatchDivider::suffix) reversed [])
      (sccLiftBatchCfg (some .emit) archive suffix reversed []) 1 := by
  apply sccLiftBatchOne
  change some (⟨some .emit,sccLiftBatchInitial,
    Function.update (sccLiftBatchTapes archive (sccLiftBatchDivider::suffix) reversed []) 18 suffix⟩ :
    SccLiftBatchHost.Cfg) = _
  rw [sccLiftBatchSetQueue]
  rfl

private noncomputable def sccLiftBatchStepRun {n : ℕ} (records : List (SccLiftBatchRecord n))
    (key : SccLiftBatchArc n) (suffix reversed : SccLiftBatchWord) :
    let archive := encodeSteinerUnarySccLiftArchive records
    let input := encodeSteinerUnarySccLiftQueryStep key suffix
    let reply := encodeSteinerUnarySccLiftBest (steinerUnarySccLiftRepresentative key records)
    let width := archive.length+(encodeSteinerUnaryCutRowStream [key]).length
    SccLiftBatchRun (sccLiftBatchCfg (some (.step SccLiftBatchStep.main)) archive input reversed [])
      (sccLiftBatchCfg (some .next) archive suffix (reply++reversed) []) (steinerUnarySccLiftQueryStepClock.eval width) := by
  intro archive input reply width
  let first := steinerUnarySccLiftQueryStepStart archive input reversed
  let last := steinerUnarySccLiftQueryStepHalted archive suffix (reply++reversed)
  let mount := sccLiftBatchTag.returningConfiguration (K := Fin 20) .next
  have native := sccLiftBatchTag.evaluationReturning .next (base := SccLiftBatchStep.m)
    (host := sccLiftBatchProgram) (fun _ => rfl) (steinerUnarySccLiftQueryStepMachine_run records key suffix reversed)
  have entered : mount first = sccLiftBatchCfg (some (.step SccLiftBatchStep.main)) archive input reversed [] := by
    apply congrArg (fun tapes : SccLiftBatchTapes =>
      (⟨some (.step SccLiftBatchStep.main),sccLiftBatchInitial,tapes⟩ : SccLiftBatchHost.Cfg))
    funext port
    change (first.stk port).map id = sccLiftBatchTapes archive input reversed [] port
    rw [List.map_id]
    fin_cases port <;> rfl
  have returned : mount last = sccLiftBatchCfg (some .next) archive suffix (reply++reversed) [] := by
    apply congrArg (fun tapes : SccLiftBatchTapes => (⟨some .next,sccLiftBatchInitial,tapes⟩ : SccLiftBatchHost.Cfg))
    funext port
    change (last.stk port).map id = sccLiftBatchTapes archive suffix (reply++reversed) [] port
    rw [List.map_id]
    fin_cases port <;> rfl
  rw [List.length_reverse] at native
  change SccLiftBatchRun (mount first) (mount last) (steinerUnarySccLiftQueryStepClock.eval width) at native
  rw [entered,returned] at native
  exact native

private def sccLiftBatchEmitRun (archive suffix reversed : SccLiftBatchWord) :
    SccLiftBatchRun (sccLiftBatchCfg (some .emit) archive suffix reversed [])
      (steinerUnarySccLiftBatchHalted archive suffix reversed.reverse) (reversed.length+1) := by
  let tapes := sccLiftBatchTapes archive suffix reversed []
  have reverse := sccLiftBatchEmit.runAll (host := sccLiftBatchProgram) rfl reversed tapes rfl rfl
  change SccLiftBatchRun (sccLiftBatchCfg (some .emit) archive suffix reversed [])
    ⟨none,sccLiftBatchInitial,Function.update (Function.update tapes 16 (reversed.reverse++[])) 19 []⟩
    (reversed.length+1) at reverse
  simpa only [tapes,List.append_nil,sccLiftBatchSetOutput,sccLiftBatchSetReversed,steinerUnarySccLiftBatchHalted,
    sccLiftBatchCfg] using reverse

private theorem sccLiftBatchRowLen_cons {n : ℕ} (key : SccLiftBatchArc n) (keys : List (SccLiftBatchArc n)) :
    (encodeSteinerUnaryCutRowStream (key::keys)).length =
      (encodeSteinerUnaryCutRowStream [key]).length+(encodeSteinerUnaryCutRowStream keys).length := by
  have frame : encodeSteinerUnaryCutRowStream (key::keys) =
      encodeSteinerUnaryCutRowStream [key]++encodeSteinerUnaryCutRowStream keys := sccLiftBatchRows_append [key] keys
  rw [frame,List.length_append]

private theorem sccLiftBatchCount_le {n : ℕ} (keys : List (SccLiftBatchArc n)) :
    keys.length ≤ (encodeSteinerUnaryCutRowStream keys).length := by
  induction keys with
  | nil => rfl
  | cons key keys known =>
    have wide := steinerUnarySccLiftQueryStep_length key
    rw [sccLiftBatchRowLen_cons]
    simp only [List.length_cons]
    omega

private theorem sccLiftBatchClock_mono {x y : ℕ} (hle : x ≤ y) :
    steinerUnarySccLiftQueryStepClock.eval x ≤ steinerUnarySccLiftQueryStepClock.eval y := by
  have squares : x^2 ≤ y^2 := by simpa only [pow_two] using Nat.mul_le_mul hle hle
  simp only [steinerUnarySccLiftQueryStepClock,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,
    Polynomial.eval_C,Polynomial.eval_X]
  omega

private theorem sccLiftBatchRows_length {n : ℕ} (records : List (SccLiftBatchRecord n)) (keys : List (SccLiftBatchArc n)) :
    (encodeSteinerUnaryCutRowStream (steinerUnarySccLiftChoices records keys)).reverse.length ≤
      keys.length*(encodeSteinerUnarySccLiftArchive records).length := by
  induction keys with
  | nil =>
    change 0 ≤ _
    exact Nat.zero_le _
  | cons key keys known =>
    rw [steinerUnarySccLiftChoices_reverse_cons,List.length_append]
    calc
      _ ≤ keys.length*(encodeSteinerUnarySccLiftArchive records).length+(encodeSteinerUnarySccLiftArchive records).length :=
        Nat.add_le_add known (steinerUnarySccLiftRepresentative_length_le_archive records key)
      _ = _ := by simp only [List.length_cons,Nat.succ_mul]

private noncomputable def sccLiftBatchLoop {n : ℕ} (records : List (SccLiftBatchRecord n))
    (keys : List (SccLiftBatchArc n)) (suffix reversed : SccLiftBatchWord) :
    let archive := encodeSteinerUnarySccLiftArchive records
    let queue := encodeSteinerUnarySccLiftQueries keys suffix
    let result := (encodeSteinerUnaryCutRowStream (steinerUnarySccLiftChoices records keys)).reverse++reversed
    let width := archive.length+(encodeSteinerUnaryCutRowStream keys).length
    SccLiftBatchRun (sccLiftBatchCfg (some .next) archive queue reversed [])
      (sccLiftBatchCfg (some .emit) archive suffix result [])
      ((steinerUnarySccLiftQueryStepClock.eval width+1)*keys.length+1) := by
  induction keys generalizing reversed with
  | nil => exact sccLiftBatchDividerRun (encodeSteinerUnarySccLiftArchive records) suffix reversed
  | cons key keys ih =>
    intro archive queue result width
    let remaining := encodeSteinerUnarySccLiftQueries keys suffix
    let framed := encodeSteinerUnarySccLiftQueryStep key remaining
    let reply := encodeSteinerUnarySccLiftBest (steinerUnarySccLiftRepresentative key records)
    let updated := reply++reversed
    have next := sccLiftBatchNextRun key remaining archive reversed
    have step := sccLiftBatchStepRun records key remaining reversed
    have tail := ih updated
    have run := sccLiftBatchThen (sccLiftBatchThen next step) tail
    have queueShape : queue = framed := sccLiftBatchQuery_cons key keys suffix
    have resultShape : (encodeSteinerUnaryCutRowStream (steinerUnarySccLiftChoices records keys)).reverse++updated =
        result := by
      simp only [updated,reply,result,steinerUnarySccLiftChoices_reverse_cons,List.append_assoc]
    change SccLiftBatchRun (sccLiftBatchCfg (some .next) archive framed reversed [])
      (sccLiftBatchCfg (some .emit) archive suffix
        ((encodeSteinerUnaryCutRowStream (steinerUnarySccLiftChoices records keys)).reverse++updated) []) _ at run
    rw [← queueShape,resultShape] at run
    let perKey := steinerUnarySccLiftQueryStepClock.eval width+1
    let keyWidth := archive.length+(encodeSteinerUnaryCutRowStream [key]).length
    let laterWidth := archive.length+(encodeSteinerUnaryCutRowStream keys).length
    have headWidth : keyWidth ≤ width := by
      dsimp only [keyWidth,width]
      rw [sccLiftBatchRowLen_cons key keys]
      omega
    have tailWidth : laterWidth ≤ width := by
      dsimp only [laterWidth,width]
      rw [sccLiftBatchRowLen_cons key keys]
      omega
    have headFits : 1+steinerUnarySccLiftQueryStepClock.eval keyWidth ≤ perKey := by
      have tick := sccLiftBatchClock_mono headWidth
      dsimp only [perKey]
      omega
    have tailFits : (steinerUnarySccLiftQueryStepClock.eval laterWidth+1)*keys.length+1 ≤ perKey*keys.length+1 :=
      Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.add_le_add_right (sccLiftBatchClock_mono tailWidth) _)) _
    refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
    calc
      _ ≤ perKey+(perKey*keys.length+1) := Nat.add_le_add headFits tailFits
      _ = (steinerUnarySccLiftQueryStepClock.eval width+1)*(key::keys).length+1 := by
        simp only [perKey,List.length_cons,Nat.mul_succ]
        omega

/-- The repeated quadratic queries and final output pass have a cubic transition bound. -/
noncomputable def steinerUnarySccLiftBatchClock : Polynomial ℕ :=
  Polynomial.C 26*Polynomial.X^3+Polynomial.C 53*Polynomial.X^2+Polynomial.C 10*Polynomial.X+Polynomial.C 2

/-- Lift the complete selected stream and return the ordered original rows and preserved archive. -/
noncomputable def steinerUnarySccLiftBatchMachine_run {n : ℕ} (records : List (SccLiftBatchRecord n))
    (keys : List (SccLiftBatchArc n)) (suffix : SccLiftBatchWord) :
    let archive := encodeSteinerUnarySccLiftArchive records
    let queue := encodeSteinerUnarySccLiftQueries keys suffix
    let output := encodeSteinerUnaryCutRowStream (steinerUnarySccLiftChoices records keys)
    let width := archive.length+(encodeSteinerUnaryCutRowStream keys).length
    SccLiftBatchRun (steinerUnarySccLiftBatchStart archive queue)
      (steinerUnarySccLiftBatchHalted archive suffix output) (steinerUnarySccLiftBatchClock.eval width) := by
  intro archive queue output width
  have scan := sccLiftBatchLoop records keys suffix []
  simp only [List.append_nil] at scan
  have emit := sccLiftBatchEmitRun archive suffix output.reverse
  rw [List.reverse_reverse,List.length_reverse] at emit
  have both := sccLiftBatchThen scan emit
  have count : keys.length ≤ width := (sccLiftBatchCount_le keys).trans (Nat.le_add_left _ _)
  have available : archive.length ≤ width := Nat.le_add_right _ _
  have result : output.length ≤ keys.length*archive.length := by
    simpa only [output,List.length_reverse] using sccLiftBatchRows_length records keys
  have resultFits : output.length ≤ width^2 := by
    rw [pow_two]
    exact result.trans (Nat.mul_le_mul count available)
  refine ⟨both.toEvalsTo,both.steps_le_m.trans ?_⟩
  change (steinerUnarySccLiftQueryStepClock.eval width+1)*keys.length+1+(output.length+1) ≤ _
  calc
    _ ≤ (steinerUnarySccLiftQueryStepClock.eval width+1)*width+1+(width^2+1) :=
      Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left _ count) _) (Nat.add_le_add_right resultFits _)
    _ = _ := by
      simp only [steinerUnarySccLiftQueryStepClock,steinerUnarySccLiftBatchClock,Polynomial.eval_add,
        Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_C,Polynomial.eval_X]
      ring

end OnlineReachabilityPreservers
