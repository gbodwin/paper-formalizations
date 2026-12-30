import OnlineReachabilityPreservers.SteinerUnaryForestScheduledTierRunMachine

/-! Decode and execute one tier directly from the raw graph schedule. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev RawScheduledTierSymbol := SteinerForestScheduledTierFrameSymbol
private abbrev RawScheduledTierDecoder (h : ℕ) := steinerUnaryForestRoundingJobLegMachine h
private abbrev RawScheduledTierWorker (h : ℕ) := steinerUnaryForestScheduledTierRunMachine h
private abbrev RawScheduledTierDecoderLabel := (RawScheduledTierDecoder 0).Λ
private abbrev RawScheduledTierDecoderRegister := (RawScheduledTierDecoder 0).σ
private abbrev RawScheduledTierWorkerLabel := (RawScheduledTierWorker 0).Λ
private abbrev RawScheduledTierWorkerRegister := (RawScheduledTierWorker 0).σ

private instance : DecidableEq SteinerForestRoundingJobLegSymbol :=
  inferInstanceAs (DecidableEq (Bool ⊕ (SteinerUnaryRoundingRowSymbol ⊕ SteinerSeedLowCellLookupSymbol)))
private instance : DecidableEq SteinerForestOriginalTierPacketSymbol :=
  inferInstanceAs (DecidableEq (Unit ⊕ (SteinerForestOriginalRankedTierSymbol ⊕ SteinerSeedLowCellLookupSymbol)))
private instance : Fintype RawScheduledTierSymbol := (RawScheduledTierWorker 0).Γk₀Fin
private instance : Fintype RawScheduledTierDecoderLabel := (RawScheduledTierDecoder 0).ΛFin
private instance : Fintype RawScheduledTierDecoderRegister := (RawScheduledTierDecoder 0).σFin
private instance : Fintype RawScheduledTierWorkerLabel := (RawScheduledTierWorker 0).ΛFin
private instance : Fintype RawScheduledTierWorkerRegister := (RawScheduledTierWorker 0).σFin

private def rawScheduledTierBoundary : RawScheduledTierSymbol := Sum.inl ()
private def rawScheduledTierFixedWire (token : SteinerForestOriginalRankedTierSymbol) : RawScheduledTierSymbol :=
  Sum.inr (Sum.inl (Sum.inr (Sum.inl token)))
private def rawScheduledTierJobWire (token : SteinerForestRoundingJobLegSymbol) : RawScheduledTierSymbol :=
  Sum.inr (Sum.inr token)
private def rawScheduledTierDone : RawScheduledTierSymbol := rawScheduledTierJobWire (Sum.inl false)

private def rawScheduledTierFields (head tail : List SteinerForestOriginalRankedTierSymbol) : List RawScheduledTierSymbol :=
  head.map rawScheduledTierFixedWire++rawScheduledTierBoundary::(tail.map rawScheduledTierFixedWire++[rawScheduledTierBoundary])

/-- The fixed original context is followed by the raw schedule, before any leg decoding. -/
def encodeSteinerForestRawScheduledTier (h : ℕ) {n : ℕ} (graph arrivals : List (Fin n × Fin n)) (tape : List Bool)
    (stream : SteinerForestRoundingJobStream) : List SteinerForestScheduledTierFrameSymbol :=
  rawScheduledTierFields (steinerForestOriginalTierPacketHead h graph arrivals) (steinerForestOriginalTierPacketTail graph tape)++
    (encodeSteinerForestRoundingJobStream stream).map rawScheduledTierJobWire

/-- The initial schedule field is the exact native scheduler's output under the two input tags. -/
theorem encodeSteinerForestRawScheduledTier_original (h : ℕ) {n : ℕ} (graph arrivals : List (Fin n × Fin n)) (tape : List Bool) :
    encodeSteinerForestRawScheduledTier h graph arrivals tape ⟨n,steinerForestOriginalRoundingJobs h graph.toFinset⟩ =
      rawScheduledTierFields (steinerForestOriginalTierPacketHead h graph arrivals) (steinerForestOriginalTierPacketTail graph tape)++
        (steinerUnaryForestOriginalRoundingJobsAnswer h graph).map (fun token => Sum.inr (Sum.inr (Sum.inr (Sum.inl token)))) := by
  unfold encodeSteinerForestRawScheduledTier
  rw [encodeSteinerForestRoundingJobStream_original,List.map_map]
  rfl

private inductive RawScheduledTierMove where
  | saveHead | saveTail | restore
  deriving DecidableEq

private instance : Fintype RawScheduledTierMove where
  elems := {.saveHead,.saveTail,.restore}
  complete part := by cases part <;> decide

private inductive RawScheduledTierLabel where
  | move (part : RawScheduledTierMove)
  | decode (label : RawScheduledTierDecoderLabel)
  | worker (label : RawScheduledTierWorkerLabel)
  | finish
  deriving Fintype

private abbrev RawScheduledTierRegister := Option RawScheduledTierSymbol × RawScheduledTierDecoderRegister × RawScheduledTierWorkerRegister
private abbrev RawScheduledTierCode := StackMachineTag.Program (Fin 91) RawScheduledTierSymbol RawScheduledTierLabel RawScheduledTierRegister

private def rawScheduledTierRegister (seen : Option RawScheduledTierSymbol) : RawScheduledTierRegister :=
  (seen,(RawScheduledTierDecoder 0).initialState,(RawScheduledTierWorker 0).initialState)
private def rawScheduledTierInitial := rawScheduledTierRegister none
private def rawScheduledTierDecodeEntry : RawScheduledTierLabel := .decode (RawScheduledTierDecoder 0).main
private def rawScheduledTierWorkerEntry : RawScheduledTierLabel := .worker (RawScheduledTierWorker 0).main
private def rawScheduledTierDecodeSlots : Fin 29 ↪ Fin 91 := Fin.castLEEmb (by decide)
private def rawScheduledTierWorkerSlots : Fin 90 ↪ Fin 91 := Fin.castLEEmb (by decide)

private def rawScheduledTierDecodeTag : StackMachineTag SteinerForestRoundingJobLegSymbol RawScheduledTierSymbol RawScheduledTierDecoderLabel
    RawScheduledTierLabel RawScheduledTierDecoderRegister RawScheduledTierRegister where
  writeSymbol := rawScheduledTierJobWire
  readSymbol
    | .inr (.inr token) => some token
    | _ => none
  writeRegister r := (none,r,(RawScheduledTierWorker 0).initialState)
  readRegister r := r.2.1
  writeLabel := .decode
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def rawScheduledTierWorkerTag : StackMachineTag RawScheduledTierSymbol RawScheduledTierSymbol RawScheduledTierWorkerLabel
    RawScheduledTierLabel RawScheduledTierWorkerRegister RawScheduledTierRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister r := (none,(RawScheduledTierDecoder 0).initialState,r)
  readRegister r := r.2.2
  writeLabel := .worker
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def rawScheduledTierMove (source destination : Fin 91) (apart : source ≠ destination) (delimiter : Option RawScheduledTierSymbol)
    (insert : List RawScheduledTierSymbol) (phase : RawScheduledTierMove) (next : RawScheduledTierLabel) :
    StackPrefixMove (Fin 91) RawScheduledTierSymbol RawScheduledTierLabel RawScheduledTierRegister where
  source := source
  destination := destination
  apart := apart
  delimiter := delimiter
  insert := insert
  again := .move phase
  after := some next
  initial := rawScheduledTierInitial
  record := rawScheduledTierRegister
  read := Prod.fst
  read_record _ := rfl

private def rawScheduledTierTransfer : RawScheduledTierMove → StackPrefixMove (Fin 91) RawScheduledTierSymbol RawScheduledTierLabel RawScheduledTierRegister
  | .saveHead => rawScheduledTierMove 0 90 (by decide) (some rawScheduledTierBoundary) [rawScheduledTierBoundary] .saveHead (.move .saveTail)
  | .saveTail => rawScheduledTierMove 0 90 (by decide) (some rawScheduledTierBoundary) [rawScheduledTierBoundary] .saveTail rawScheduledTierDecodeEntry
  | .restore => rawScheduledTierMove 90 0 (by decide) none [] .restore rawScheduledTierWorkerEntry

private def rawScheduledTierProgram (h : ℕ) : RawScheduledTierLabel → RawScheduledTierCode
  | .move phase => (rawScheduledTierTransfer phase).code
  | .decode label => StackIndexEmbedding.statement rawScheduledTierDecodeSlots
      (rawScheduledTierDecodeTag.returningStatement (.move .restore) ((RawScheduledTierDecoder h).m label))
  | .worker label => StackIndexEmbedding.statement rawScheduledTierWorkerSlots
      (rawScheduledTierWorkerTag.returningStatement .finish ((RawScheduledTierWorker h).m label))
  | .finish => halt

/-- Keep the original context on a passive tape while the raw job is decoded. -/
abbrev steinerUnaryForestRawScheduledTierMachine (h : ℕ) : FinTM2 where
  K := Fin 91
  k₀ := 0
  k₁ := 0
  Γ _ := RawScheduledTierSymbol
  Λ := RawScheduledTierLabel
  σ := RawScheduledTierRegister
  m := rawScheduledTierProgram h
  initialState := rawScheduledTierInitial
  main := .move .saveHead

private def rawScheduledTierTapes (word held : List RawScheduledTierSymbol) : Fin 91 → List RawScheduledTierSymbol :=
  Function.update (Function.update (fun _ => []) 90 held) 0 word

private def rawScheduledTierCfg (h : ℕ) (label : Option RawScheduledTierLabel) (word held : List RawScheduledTierSymbol) :
    (steinerUnaryForestRawScheduledTierMachine h).Cfg := ⟨label,rawScheduledTierInitial,rawScheduledTierTapes word held⟩

private abbrev RawScheduledTierRun {h : ℕ} (a b : (steinerUnaryForestRawScheduledTierMachine h).Cfg) (time : ℕ) :=
  EvalsToInTime (steinerUnaryForestRawScheduledTierMachine h).step a (some b) time

private def rawScheduledTierThen {h : ℕ} {a b c : (steinerUnaryForestRawScheduledTierMachine h).Cfg} {x y : ℕ}
    (first : RawScheduledTierRun (h := h) a b x) (second : RawScheduledTierRun (h := h) b c y) : RawScheduledTierRun (h := h) a c (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ first second

private def rawScheduledTierSave (h : ℕ) (phase : RawScheduledTierMove) (isSave : phase = .saveHead ∨ phase = .saveTail)
    (field : List SteinerForestOriginalRankedTierSymbol) (rest held : List RawScheduledTierSymbol) :
    let word := field.map rawScheduledTierFixedWire
    RawScheduledTierRun (h := h) (rawScheduledTierCfg h (some (.move phase)) (word++rawScheduledTierBoundary::rest) held)
      (rawScheduledTierCfg h (rawScheduledTierTransfer phase).after rest (rawScheduledTierBoundary::(word.reverse++held))) (field.length+1) := by
  let word := field.map rawScheduledTierFixedWire
  let part := rawScheduledTierTransfer phase
  let tapes := rawScheduledTierTapes (word++rawScheduledTierBoundary::rest) held
  have again : part.again = .move phase := by rcases isSave with rfl|rfl <;> rfl
  have initial : part.initial = rawScheduledTierInitial := by rcases isSave with rfl|rfl <;> rfl
  have on : rawScheduledTierProgram h part.again = part.code := by rw [again]; rfl
  have input : tapes part.source = word++rawScheduledTierBoundary::rest := by rcases isSave with rfl|rfl <;> rfl
  have allowed (symbol : RawScheduledTierSymbol) (mem : symbol ∈ word) : part.accept (some symbol) = true := by
    obtain ⟨token,_,rfl⟩ := List.mem_map.mp mem
    rcases isSave with rfl|rfl <;> rfl
  have stop : part.accept (rawScheduledTierBoundary::rest).head? = false := by rcases isSave with rfl|rfl <;> rfl
  have move := part.run (host := rawScheduledTierProgram h) on word (rawScheduledTierBoundary::rest) tapes input allowed stop
  have result : part.afterTapes word (rawScheduledTierBoundary::rest) tapes =
      rawScheduledTierTapes rest (rawScheduledTierBoundary::(word.reverse++held)) := by
    have fixed : part.source = 0 ∧ part.destination = 90 ∧ part.insert = [rawScheduledTierBoundary] := by rcases isSave with rfl|rfl <;> exact ⟨rfl,rfl,rfl⟩
    unfold StackPrefixMove.afterTapes
    rw [fixed.1,fixed.2.1,fixed.2.2]
    change Function.update (Function.update tapes 90 (rawScheduledTierBoundary::(word.reverse++held))) 0 rest = _
    simp only [tapes,rawScheduledTierTapes,Function.update_comm (by decide : (90 : Fin 91) ≠ 0),Function.update_idem]
  rw [again,initial,result] at move
  have length : word.length = field.length := List.length_map _
  rw [length] at move
  exact move

private def rawScheduledTierSaveContext (h : ℕ) (head tail : List SteinerForestOriginalRankedTierSymbol) (schedule : List RawScheduledTierSymbol) :
    let fields := rawScheduledTierFields head tail
    RawScheduledTierRun (h := h) (rawScheduledTierCfg h (some (.move .saveHead)) (fields++schedule) [])
      (rawScheduledTierCfg h (some rawScheduledTierDecodeEntry) schedule fields.reverse) (fields.length) := by
  let headWord := head.map rawScheduledTierFixedWire
  let tailWord := tail.map rawScheduledTierFixedWire
  have first := rawScheduledTierSave h .saveHead (Or.inl rfl) head (tailWord++rawScheduledTierBoundary::schedule) []
  have second := rawScheduledTierSave h .saveTail (Or.inr rfl) tail schedule (rawScheduledTierBoundary::(headWord.reverse++[]))
  change RawScheduledTierRun (h := h) (rawScheduledTierCfg h (some (.move .saveHead))
    (headWord++rawScheduledTierBoundary::(tailWord++rawScheduledTierBoundary::schedule)) [])
    (rawScheduledTierCfg h (some (.move .saveTail)) (tailWord++rawScheduledTierBoundary::schedule)
      (rawScheduledTierBoundary::(headWord.reverse++[]))) (head.length+1) at first
  change RawScheduledTierRun (h := h) (rawScheduledTierCfg h (some (.move .saveTail))
    (tailWord++rawScheduledTierBoundary::schedule) (rawScheduledTierBoundary::(headWord.reverse++[])))
    (rawScheduledTierCfg h (some rawScheduledTierDecodeEntry) schedule
      (rawScheduledTierBoundary::(tailWord.reverse++rawScheduledTierBoundary::(headWord.reverse++[])))) (tail.length+1) at second
  have run := rawScheduledTierThen (h := h) first second
  have start : rawScheduledTierFields head tail++schedule = headWord++rawScheduledTierBoundary::(tailWord++rawScheduledTierBoundary::schedule) := by
    simp only [rawScheduledTierFields,headWord,tailWord,List.append_assoc,List.cons_append,List.nil_append]
  have finish : (rawScheduledTierFields head tail).reverse = rawScheduledTierBoundary::(tailWord.reverse++rawScheduledTierBoundary::(headWord.reverse++[])) := by
    simp only [rawScheduledTierFields,headWord,tailWord,List.reverse_append,List.reverse_cons,List.reverse_nil,
      List.append_assoc,List.cons_append,List.append_nil,List.nil_append]
  have length : (rawScheduledTierFields head tail).length = (head.length+1)+(tail.length+1) := by
    simp only [rawScheduledTierFields,List.length_append,List.length_cons,List.length_map,List.length_nil]
    omega
  rw [← start,← finish,← length] at run
  exact run

private noncomputable def rawScheduledTierDecodeStage (h : ℕ) (stream : SteinerForestRoundingJobStream) (held : List RawScheduledTierSymbol) :
    let input := encodeSteinerForestRoundingJobStream stream
    let output := steinerForestRoundingJobLegAnswer h stream
    RawScheduledTierRun (h := h) (rawScheduledTierCfg h (some rawScheduledTierDecodeEntry) (input.map rawScheduledTierJobWire) held)
      (rawScheduledTierCfg h (some (.move .restore)) (output.map rawScheduledTierJobWire) held) ((steinerUnaryForestRoundingJobLegClock h).eval input.length) := by
  let input := encodeSteinerForestRoundingJobStream stream
  let output := steinerForestRoundingJobLegAnswer h stream
  let decoder := RawScheduledTierDecoder h
  let extra : Fin 91 → List RawScheduledTierSymbol := Function.update (fun _ => []) 90 held
  have vacant (slot : Fin 29) : extra (rawScheduledTierDecodeSlots slot) = [] := by
    apply Function.update_of_ne
    intro eq
    have outside := slot.isLt
    have same : slot.val = 90 := congrArg Fin.val eq
    omega
  have start := StackIndexEmbedding.mountedReturn_mappedSingleton rawScheduledTierDecodeSlots rawScheduledTierDecodeTag (.move .restore) extra vacant
    (initList decoder input) 0 input rawScheduledTierDecodeEntry rawScheduledTierInitial rfl rfl (fun _ => rfl)
  have finish := StackIndexEmbedding.mountedReturn_mappedSingleton rawScheduledTierDecodeSlots rawScheduledTierDecodeTag (.move .restore) extra vacant
    (haltList decoder output) 0 output (.move .restore) rawScheduledTierInitial rfl rfl (fun _ => rfl)
  have run := StackIndexEmbedding.mountedReturn_run rawScheduledTierDecodeSlots rawScheduledTierDecodeTag (.move .restore) extra
    (base := decoder.m) (host := rawScheduledTierProgram h) (fun _ => rfl) (steinerUnaryForestRoundingJobLegMachine_run h stream)
  rw [start,finish] at run
  exact run

private def rawScheduledTierRestore (h : ℕ) (fields reply : List RawScheduledTierSymbol) :
    RawScheduledTierRun (h := h) (rawScheduledTierCfg h (some (.move .restore)) reply fields.reverse)
      (rawScheduledTierCfg h (some rawScheduledTierWorkerEntry) (fields++reply) []) (fields.length+1) := by
  let part := rawScheduledTierTransfer .restore
  let tapes := rawScheduledTierTapes reply fields.reverse
  have move := part.runAll (host := rawScheduledTierProgram h) rfl fields.reverse tapes rfl rfl
  have result : part.afterTapes fields.reverse [] tapes = rawScheduledTierTapes (fields++reply) [] := by
    change Function.update (Function.update tapes 0 ([]++fields.reverse.reverse++reply)) 90 [] = _
    simp only [tapes,rawScheduledTierTapes,List.nil_append,List.reverse_reverse,Function.update_idem,
      Function.update_comm (by decide : (90 : Fin 91) ≠ 0)]
  rw [result,List.length_reverse] at move
  exact move

private theorem rawScheduledTierWorkerInput (h : ℕ) {n : ℕ} (graph arrivals : List (Fin n × Fin n)) (tape : List Bool)
    (stream : SteinerForestRoundingJobStream) :
    rawScheduledTierFields (steinerForestOriginalTierPacketHead h graph arrivals) (steinerForestOriginalTierPacketTail graph tape)++
      (steinerForestRoundingJobLegAnswer h stream).map rawScheduledTierJobWire = encodeSteinerForestScheduledTierRun h graph arrivals tape stream := by
  unfold encodeSteinerForestScheduledTierRun
  rw [encodeSteinerForestScheduledTierFrame_ofStream]
  simp only [rawScheduledTierFields,List.append_assoc,List.cons_append]
  rfl

private noncomputable def rawScheduledTierWorkerStage (h : ℕ) {input output : List RawScheduledTierSymbol} {time : ℕ}
    (native : TM2OutputsInTime (RawScheduledTierWorker h) input (some output) time) :
    RawScheduledTierRun (h := h) (rawScheduledTierCfg h (some rawScheduledTierWorkerEntry) input [])
      (rawScheduledTierCfg h none output []) (time+1) := by
  let worker := RawScheduledTierWorker h
  let extra : Fin 91 → List RawScheduledTierSymbol := fun _ => []
  have start := StackIndexEmbedding.mountedReturn_singleton rawScheduledTierWorkerSlots rawScheduledTierWorkerTag .finish extra (fun _ => rfl) rfl
    (initList worker input) 0 input rawScheduledTierWorkerEntry rawScheduledTierInitial rfl rfl (fun _ => rfl)
  have finish := StackIndexEmbedding.mountedReturn_singleton rawScheduledTierWorkerSlots rawScheduledTierWorkerTag .finish extra (fun _ => rfl) rfl
    (haltList worker output) 0 output .finish rawScheduledTierInitial rfl rfl (fun _ => rfl)
  have run := StackIndexEmbedding.mountedReturn_run rawScheduledTierWorkerSlots rawScheduledTierWorkerTag .finish extra
    (base := worker.m) (host := rawScheduledTierProgram h) (fun _ => rfl) native
  rw [start,finish] at run
  have workerRun : RawScheduledTierRun (h := h) (rawScheduledTierCfg h (some rawScheduledTierWorkerEntry) input [])
      (rawScheduledTierCfg h (some .finish) output []) time := by
    have emptyTape : Function.update (fun _ : Fin 91 => ([] : List RawScheduledTierSymbol)) 90 [] = extra := by
      exact Function.update_eq_self 90 _
    unfold rawScheduledTierCfg rawScheduledTierTapes
    rw [emptyTape]
    exact run
  have stop : RawScheduledTierRun (h := h) (rawScheduledTierCfg h (some .finish) output []) (rawScheduledTierCfg h none output []) 1 := ⟨⟨1,rfl⟩,le_rfl⟩
  exact rawScheduledTierThen workerRun stop

private theorem rawScheduledTierPolyMono (p : Polynomial ℕ) : Monotone p.eval := by
  intro a b bound
  change p.eval a ≤ p.eval b
  rw [Polynomial.eval_eq_sum_range,Polynomial.eval_eq_sum_range]
  exact Finset.sum_le_sum fun _ _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left bound _)

private noncomputable def rawScheduledTierInputBound (h : ℕ) : Polynomial ℕ := Polynomial.C 2*Polynomial.X+Polynomial.C (h+3)

private theorem rawScheduledTierWorkerInput_bound (h : ℕ) {n : ℕ} (graph arrivals : List (Fin n × Fin n)) (tape : List Bool)
    (stream : SteinerForestRoundingJobStream) :
    (encodeSteinerForestScheduledTierRun h graph arrivals tape stream).length ≤
      (rawScheduledTierInputBound h).eval (encodeSteinerForestRawScheduledTier h graph arrivals tape stream).length := by
  rw [← rawScheduledTierWorkerInput]
  have bound := steinerForestRoundingJobLegAnswer_length_le h stream
  simp only [encodeSteinerForestRawScheduledTier,rawScheduledTierInputBound,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,
    Polynomial.eval_X,List.length_append,List.length_map]
  omega

/-- Fixed-height clock for saving context, decoding the raw head, and executing that tier. -/
noncomputable def steinerUnaryForestRawScheduledTierClock (h : ℕ) : Polynomial ℕ :=
  Polynomial.C 2*Polynomial.X+Polynomial.C 2+steinerUnaryForestRoundingJobLegClock h+
    (steinerUnaryForestScheduledTierRunClock h).comp (rawScheduledTierInputBound h)

private theorem rawScheduledTierSingleton (h : ℕ) (label : Option RawScheduledTierLabel) (word : List RawScheduledTierSymbol) :
    rawScheduledTierCfg h label word [] = ⟨label,rawScheduledTierInitial,fun slot => if slot = 0 then word else []⟩ := by
  apply congrArg (TM2.Cfg.mk label rawScheduledTierInitial)
  funext slot
  by_cases zero : slot = 0
  · subst slot
    rfl
  · simp only [rawScheduledTierTapes,Function.update_eq_self,Function.update_of_ne zero,ite_eq_right zero]

private noncomputable def rawScheduledTierCompose (h : ℕ) {n : ℕ} (graph arrivals : List (Fin n × Fin n)) (tape : List Bool)
    (stream : SteinerForestRoundingJobStream) {output : List RawScheduledTierSymbol}
    (worker : TM2OutputsInTime (RawScheduledTierWorker h) (encodeSteinerForestScheduledTierRun h graph arrivals tape stream) (some output)
      ((steinerUnaryForestScheduledTierRunClock h).eval (encodeSteinerForestScheduledTierRun h graph arrivals tape stream).length)) :
    let raw := encodeSteinerForestRawScheduledTier h graph arrivals tape stream
    TM2OutputsInTime (steinerUnaryForestRawScheduledTierMachine h) raw (some output) ((steinerUnaryForestRawScheduledTierClock h).eval raw.length) := by
  let head := steinerForestOriginalTierPacketHead h graph arrivals
  let tail := steinerForestOriginalTierPacketTail graph tape
  let fields := rawScheduledTierFields head tail
  let schedule := encodeSteinerForestRoundingJobStream stream
  let later := steinerForestRoundingJobLegAnswer h stream
  let raw := encodeSteinerForestRawScheduledTier h graph arrivals tape stream
  let middle := encodeSteinerForestScheduledTierRun h graph arrivals tape stream
  have save := rawScheduledTierSaveContext h head tail (schedule.map rawScheduledTierJobWire)
  have decode := rawScheduledTierDecodeStage h stream fields.reverse
  have restore := rawScheduledTierRestore h fields (later.map rawScheduledTierJobWire)
  have handoff : fields++later.map rawScheduledTierJobWire = middle := rawScheduledTierWorkerInput h graph arrivals tape stream
  rw [handoff] at restore
  have run := rawScheduledTierThen (rawScheduledTierThen (rawScheduledTierThen save decode) restore) (rawScheduledTierWorkerStage h worker)
  change RawScheduledTierRun (h := h) (rawScheduledTierCfg h (some (.move .saveHead)) raw []) (rawScheduledTierCfg h none output []) _ at run
  rw [rawScheduledTierSingleton,rawScheduledTierSingleton] at run
  have first := rawScheduledTierPolyMono (steinerUnaryForestRoundingJobLegClock h) (show schedule.length ≤ raw.length by
    change schedule.length ≤ (fields++schedule.map rawScheduledTierJobWire).length
    simp only [List.length_append,List.length_map,Nat.le_add_left])
  have second := rawScheduledTierPolyMono (steinerUnaryForestScheduledTierRunClock h) (rawScheduledTierWorkerInput_bound h graph arrivals tape stream)
  have fixed : fields.length ≤ raw.length := by
    change fields.length ≤ (fields++schedule.map rawScheduledTierJobWire).length
    simp only [List.length_append,Nat.le_add_right]
  refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
  change fields.length+(steinerUnaryForestRoundingJobLegClock h).eval schedule.length+(fields.length+1)+
    ((steinerUnaryForestScheduledTierRunClock h).eval middle.length+1) ≤ (steinerUnaryForestRawScheduledTierClock h).eval raw.length
  simp only [steinerUnaryForestRawScheduledTierClock,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X,Polynomial.eval_comp]
  change (steinerUnaryForestRoundingJobLegClock h).eval schedule.length ≤
    (steinerUnaryForestRoundingJobLegClock h).eval raw.length at first
  change (steinerUnaryForestScheduledTierRunClock h).eval middle.length ≤
    (steinerUnaryForestScheduledTierRunClock h).eval ((rawScheduledTierInputBound h).eval raw.length) at second
  omega

/-- From the raw finished schedule, stop without making a tier call. -/
noncomputable def steinerUnaryForestRawScheduledTierMachine_run_finished (h : ℕ) {n : ℕ} (graph arrivals : List (Fin n × Fin n)) (tape : List Bool) :
    let raw := encodeSteinerForestRawScheduledTier h graph arrivals tape ⟨n,[]⟩
    TM2OutputsInTime (steinerUnaryForestRawScheduledTierMachine h) raw (some [rawScheduledTierDone])
      ((steinerUnaryForestRawScheduledTierClock h).eval raw.length) :=
  rawScheduledTierCompose h graph arrivals tape ⟨n,[]⟩ (steinerUnaryForestScheduledTierRunMachine_run_finished h graph arrivals tape)

/-- The raw original head reaches the tier worker with its actual coordinates and retains all later job rows. -/
noncomputable def steinerUnaryForestRawScheduledTierMachine_run_original (h : ℕ) {n : ℕ} (graph arrivals : List (Fin n × Fin n)) (tape : List Bool)
    (job : SteinerForestRoundingJob) (member : job ∈ steinerForestOriginalRoundingJobs h graph.toFinset) (rest : List SteinerForestRoundingJob) :
    let stream : SteinerForestRoundingJobStream := ⟨n,job::rest⟩
    let raw := encodeSteinerForestRawScheduledTier h graph arrivals tape stream
    let coords := steinerForestScheduledTierCoordinates h graph.toFinset job member
    let reply := steinerForestScheduledTierOriginalReply h graph tape job member
    TM2OutputsInTime (steinerUnaryForestRawScheduledTierMachine h) raw (some (steinerForestScheduledTierRunAnswer h graph arrivals coords reply stream))
      ((steinerUnaryForestRawScheduledTierClock h).eval raw.length) :=
  rawScheduledTierCompose h graph arrivals tape ⟨n,job::rest⟩ (steinerUnaryForestScheduledTierRunMachine_run_original h graph arrivals tape job member rest)

/-- The raw step retains the same tier result and schedule with polynomial output size. -/
noncomputable def steinerUnaryForestRawScheduledTierFrameSize (h : ℕ) : Polynomial ℕ :=
  (steinerUnaryForestScheduledTierRunFrameSize h).comp (rawScheduledTierInputBound h)

theorem steinerForestRawScheduledTierAnswer_length_le (h : ℕ) {n : ℕ} (graph arrivals : List (Fin n × Fin n)) (tape : List Bool)
    (job : SteinerForestRoundingJob) (member : job ∈ steinerForestOriginalRoundingJobs h graph.toFinset) (rest : List SteinerForestRoundingJob) :
    let stream : SteinerForestRoundingJobStream := ⟨n,job::rest⟩
    let coords := steinerForestScheduledTierCoordinates h graph.toFinset job member
    let reply := steinerForestScheduledTierOriginalReply h graph tape job member
    (steinerForestScheduledTierRunAnswer h graph arrivals coords reply stream).length ≤
      (steinerUnaryForestRawScheduledTierFrameSize h).eval (encodeSteinerForestRawScheduledTier h graph arrivals tape stream).length := by
  intro stream coords reply
  apply (steinerForestScheduledTierRunAnswer_length_le h graph arrivals tape job member rest).trans
  rw [steinerUnaryForestRawScheduledTierFrameSize,Polynomial.eval_comp]
  exact rawScheduledTierPolyMono _ (rawScheduledTierWorkerInput_bound h graph arrivals tape stream)

end OnlineReachabilityPreservers
