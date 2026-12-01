import OnlineReachabilityPreservers.SteinerStackOutputSize
import OnlineReachabilityPreservers.SteinerUnaryGraphSeedChoicesMachine

/-! Separate the native seed outcomes before late service. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev LateSeedSymbol := SteinerGraphSeedStartSymbol
private abbrev LateSeedWord := List LateSeedSymbol

/-- Initialization can exhaust the input, exhaust the saved budget while
decoding, or supply the complete decoded fields. -/
inductive SteinerLateSeedStatus where
  | sampleShort
  | decoderShort
  | ready
  deriving DecidableEq

/-- Each outcome has a distinct leading symbol for the service dispatcher. -/
def steinerLateSeedStatusTag : SteinerLateSeedStatus → LateSeedSymbol
  | .sampleShort => Sum.inl ()
  | .decoderShort => Sum.inr (Sum.inl true)
  | .ready => steinerGraphSeedEarlyDivider

private def lateSeedBits (bits : List Bool) : LateSeedWord :=
  bits.map fun bit => steinerGraphSeedWordSymbol (some bit)

private def lateSeedTrailer (external : List Bool) : LateSeedWord :=
  Sum.inl () :: lateSeedBits external

/-- The original unary hub rows, unary arc rows, and two unread bit
suffixes, in the order emitted by the source decoder. -/
def steinerLateDecodedSeedPayload {w n m : ℕ} (fields : SteinerSeedFieldLists w n m)
    (external : List Bool) : LateSeedWord :=
  encodeSteinerSeedIndexUnaryField fields.2.1 ++ steinerSeedIndexFieldEnd false ::
    (encodeSteinerSeedIndexUnaryField fields.2.2.1 ++ steinerSeedIndexFieldEnd true ::
      (lateSeedBits fields.2.2.2 ++ lateSeedTrailer external))

private def lateSeedDecodedAnswer {w n m : ℕ} (decoded : Option (SteinerSeedFieldLists w n m))
    (external : List Bool) : SteinerLateSeedStatus × LateSeedWord × LateSeedWord :=
  match decoded with
  | none => (.decoderShort, lateSeedBits external, [])
  | some fields => (.ready, steinerLateDecodedSeedPayload fields external,
      (encodeSteinerGraphSeedEarlyValues fields.1).reverse)

/-- The status, live payload and byte-reversed early-choice word of
the exact source sampling and decoding outcome. -/
def steinerUnaryLateSeedStatusAnswer (h : ℕ) {n : ℕ} (rows : List (Fin n × Fin n)) (tape : List Bool) :
    SteinerLateSeedStatus × LateSeedWord × LateSeedWord :=
  let budget := steinerBitBudget rows.toFinset h
  if tape.length < budget then (.sampleShort, [], [])
  else lateSeedDecodedAnswer (steinerGraphSeedFieldsOfTape h rows (tape.take budget)) (tape.drop budget)

private instance : DecidableEq LateSeedSymbol :=
  inferInstanceAs (DecidableEq (Unit ⊕ (Bool ⊕ (Bool ⊕ Option Bool))))
private instance : Fintype LateSeedSymbol := steinerSeedAllValuesMachine.Γk₀Fin
private abbrev LateSeedRegister := Option LateSeedSymbol
private abbrev LateSeedCode := StackMachineTag.Program (Fin 2) LateSeedSymbol Unit LateSeedRegister

private def lateSeedFinish (status : SteinerLateSeedStatus) : LateSeedCode :=
  push 0 (fun _ => steinerLateSeedStatusTag status) (load (fun _ => none) halt)

private def lateSeedProgram : LateSeedCode :=
  pop 0 (fun _ => id) <|
    branch Option.isNone (lateSeedFinish .sampleShort) <|
      branch (fun seen => decide (seen = some (Sum.inl ()))) (lateSeedFinish .decoderShort) <|
        branch (fun seen => decide (seen = some steinerGraphSeedEarlyDivider)) (lateSeedFinish .ready) <|
          push 1 (fun symbol => symbol.getD (Sum.inl ())) (load (fun _ => none) (goto fun _ => ()))

/-- Read the native choices reply, saving only the early prefix on its
own tape and tagging all three outcomes on the live tape. -/
abbrev steinerUnaryLateSeedStatusMachine : FinTM2 where
  K := Fin 2
  k₀ := 0
  k₁ := 0
  Γ _ := LateSeedSymbol
  Λ := Unit
  main := ()
  σ := LateSeedRegister
  initialState := none
  m _ := lateSeedProgram

private abbrev LateSeedHost := steinerUnaryLateSeedStatusMachine
private def lateSeedTapes (live early : LateSeedWord) : Fin 2 → LateSeedWord := ![live,early]
private def lateSeedCfg (label : Option Unit) (live early : LateSeedWord) : LateSeedHost.Cfg :=
  ⟨label,none,lateSeedTapes live early⟩
private abbrev LateSeedRun (first last : LateSeedHost.Cfg) (ticks : ℕ) :=
  EvalsToInTime LateSeedHost.step first (some last) ticks

/-- Exact final configuration, including the reversed early-choice tape. -/
def steinerUnaryLateSeedStatusHalted (status : SteinerLateSeedStatus) (live early : LateSeedWord) :
    steinerUnaryLateSeedStatusMachine.Cfg :=
  lateSeedCfg none (steinerLateSeedStatusTag status :: live) early

private theorem lateSeedSetLive (live early word : LateSeedWord) :
    Function.update (lateSeedTapes live early) 0 word = lateSeedTapes word early := by
  funext i
  fin_cases i <;> rfl

private theorem lateSeedSetEarly (live early word : LateSeedWord) :
    Function.update (lateSeedTapes live early) 1 word = lateSeedTapes live word := by
  funext i
  fin_cases i <;> rfl

private theorem lateSeedInit (input : LateSeedWord) : initList LateSeedHost input = lateSeedCfg (some ()) input [] := by
  apply congrArg (TM2.Cfg.mk (some ()) none)
  funext i
  fin_cases i <;> rfl

private def lateSeedOne {first last : LateSeedHost.Cfg} (step : LateSeedHost.step first = some last) :
    LateSeedRun first last 1 := ⟨⟨1,step⟩,le_rfl⟩

private def lateSeedCopy (symbol : LateSeedSymbol) (live early : LateSeedWord)
    (noFailure : symbol ≠ Sum.inl ()) (noDivider : symbol ≠ steinerGraphSeedEarlyDivider) :
    LateSeedRun (lateSeedCfg (some ()) (symbol :: live) early) (lateSeedCfg (some ()) live (symbol :: early)) 1 := by
  apply lateSeedOne
  simp only [FinTM2.step,TM2.step,TM2.stepAux,lateSeedCfg,lateSeedProgram,
    lateSeedTapes,Matrix.cons_val_zero,List.head?_cons,List.tail_cons,id_eq,Option.isNone_some,Bool.cond_false,
    Option.some.injEq,noFailure,noDivider,decide_false,Option.getD_some]
  change some (⟨some (),none,Function.update (Function.update (lateSeedTapes (symbol :: live) early) 0 live)
    1 (symbol :: early)⟩ : LateSeedHost.Cfg) = _
  rw [lateSeedSetLive,lateSeedSetEarly]
  rfl

private def lateSeedShort : LateSeedRun (lateSeedCfg (some ()) [] [])
    (steinerUnaryLateSeedStatusHalted .sampleShort [] []) 1 := by
  apply lateSeedOne
  change some (⟨none,none,Function.update (Function.update (lateSeedTapes [] []) 0 [])
    0 [steinerLateSeedStatusTag .sampleShort]⟩ : LateSeedHost.Cfg) = _
  rw [lateSeedSetLive,lateSeedSetLive]
  rfl

private def lateSeedDecoderShort (external : List Bool) : LateSeedRun (lateSeedCfg (some ()) (lateSeedTrailer external) [])
    (steinerUnaryLateSeedStatusHalted .decoderShort (lateSeedBits external) []) 1 := by
  apply lateSeedOne
  change some (⟨none,none,Function.update (Function.update (lateSeedTapes (lateSeedTrailer external) []) 0
    (lateSeedBits external)) 0 (steinerLateSeedStatusTag .decoderShort :: lateSeedBits external)⟩ : LateSeedHost.Cfg) = _
  rw [lateSeedSetLive,lateSeedSetLive]
  rfl

private def lateSeedReady (live early : LateSeedWord) : LateSeedRun
    (lateSeedCfg (some ()) (steinerGraphSeedEarlyDivider :: live) early)
    (steinerUnaryLateSeedStatusHalted .ready live early) 1 := by
  apply lateSeedOne
  change some (⟨none,none,Function.update (Function.update (lateSeedTapes (steinerGraphSeedEarlyDivider :: live) early) 0 live)
    0 (steinerLateSeedStatusTag .ready :: live)⟩ : LateSeedHost.Cfg) = _
  rw [lateSeedSetLive,lateSeedSetLive]
  rfl

private def lateSeedScan (word live early : LateSeedWord)
    (accepted : ∀ symbol ∈ word, symbol ≠ Sum.inl () ∧ symbol ≠ steinerGraphSeedEarlyDivider) :
    LateSeedRun (lateSeedCfg (some ()) (word ++ steinerGraphSeedEarlyDivider :: live) early)
    (steinerUnaryLateSeedStatusHalted .ready live (word.reverse ++ early)) (word.length+1) := by
  induction word generalizing early with
  | nil => simpa using lateSeedReady live early
  | cons symbol word remaining =>
    obtain ⟨noFailure,noDivider⟩ := accepted symbol List.mem_cons_self
    have first := lateSeedCopy symbol (word ++ steinerGraphSeedEarlyDivider :: live) early noFailure noDivider
    have rest := remaining (symbol :: early) (fun value present => accepted value (List.mem_cons_of_mem _ present))
    simpa only [List.cons_append,List.reverse_cons,List.append_assoc,List.singleton_append,List.nil_append,List.length_cons,
      Nat.add_comm 1] using EvalsToInTime.trans _ _ _ _ _ _ first rest

private theorem lateSeedEarlyAccepted {w : ℕ} (values : List (Fin (2^w)))
    (symbol : LateSeedSymbol) (present : symbol ∈ encodeSteinerGraphSeedEarlyValues values) :
    symbol ≠ Sum.inl () ∧ symbol ≠ steinerGraphSeedEarlyDivider := by
  rcases List.mem_map.mp present with ⟨digit,_,rfl⟩
  constructor <;> intro equal <;> cases equal

/-- A successful source packet is split in one transition per early
symbol and one for the delimiter. The hub and all later fields are preserved. -/
def steinerUnaryLateSeedStatusMachine_decoded {w n m : ℕ} (fields : SteinerSeedFieldLists w n m)
    (external : List Bool) :
    LateSeedRun (initList steinerUnaryLateSeedStatusMachine
      (encodeSteinerGraphSeedAllValuesPacket fields (lateSeedTrailer external)))
      (steinerUnaryLateSeedStatusHalted .ready (steinerLateDecodedSeedPayload fields external)
        (encodeSteinerGraphSeedEarlyValues fields.1).reverse)
      ((encodeSteinerGraphSeedEarlyValues fields.1).length+1) := by
  rw [lateSeedInit]
  simpa only [encodeSteinerGraphSeedAllValuesPacket, steinerLateDecodedSeedPayload, lateSeedBits, List.append_nil] using lateSeedScan (encodeSteinerGraphSeedEarlyValues fields.1)
    (steinerLateDecodedSeedPayload fields external) [] (lateSeedEarlyAccepted fields.1)

/-- The native choices reply gives the exact finite-tape status and
retains the decoded fields, in a number of transitions bounded by its length plus one. -/
noncomputable def steinerUnaryLateSeedStatusMachine_run (h : ℕ) {n : ℕ}
    (rows : List (Fin n × Fin n)) (tape : List Bool) :
    let input := steinerUnaryGraphSeedChoicesAnswer h rows tape
    let answer := steinerUnaryLateSeedStatusAnswer h rows tape
    LateSeedRun (initList steinerUnaryLateSeedStatusMachine input)
      (steinerUnaryLateSeedStatusHalted answer.1 answer.2.1 answer.2.2) (input.length+1) := by
  dsimp only
  let budget := steinerBitBudget rows.toFinset h
  by_cases short : tape.length < budget
  · rw [steinerUnaryGraphSeedChoicesAnswer_short h rows tape short,steinerUnaryLateSeedStatusAnswer,lateSeedInit]
    simp only [show tape.length < steinerBitBudget rows.toFinset h from short,ite_true]
    exact lateSeedShort
  let saved := tape.take budget
  have length : saved.length = budget := by simp [saved,Nat.min_eq_left (Nat.le_of_not_gt short)]
  let bits (i : Fin budget) := saved.get (Fin.cast length.symm i)
  have ofBits : List.ofFn bits = saved := by
    apply List.ext_getElem
    · simp [length]
    · intro i iBits iSaved
      simp only [List.getElem_ofFn,bits,List.get_eq_getElem,Fin.val_cast]
  have whole : List.ofFn bits ++ tape.drop budget = tape := by rw [ofBits,List.take_append_drop]
  have source := steinerUnaryGraphSeedChoicesAnswer_prefix h rows bits (tape.drop budget)
  rw [whole,ofBits] at source
  let external := tape.drop budget
  change steinerUnaryGraphSeedChoicesAnswer h rows tape =
    ((steinerGraphSeedFieldsOfTape h rows saved).map
      (fun fields => encodeSteinerGraphSeedAllValuesPacket fields (lateSeedTrailer external))).getD
        (lateSeedTrailer external) at source
  let answer := lateSeedDecodedAnswer (steinerGraphSeedFieldsOfTape h rows saved) external
  have fullAnswer : steinerUnaryLateSeedStatusAnswer h rows tape = answer := by
    simp only [steinerUnaryLateSeedStatusAnswer,show ¬tape.length < steinerBitBudget rows.toFinset h from short,ite_false]
    rfl
  rw [source,fullAnswer]
  dsimp only [answer]
  cases decoded : steinerGraphSeedFieldsOfTape h rows saved with
  | none =>
    simp only [Option.map_none,Option.getD_none,lateSeedInit,lateSeedDecodedAnswer]
    exact ⟨(lateSeedDecoderShort external).toEvalsTo,(lateSeedDecoderShort external).steps_le_m.trans (by omega)⟩
  | some fields =>
    simp only [Option.map_some,Option.getD_some,lateSeedDecodedAnswer]
    let run := steinerUnaryLateSeedStatusMachine_decoded fields external
    have fits : (encodeSteinerGraphSeedEarlyValues fields.1).length+1 ≤
        (encodeSteinerGraphSeedAllValuesPacket fields (lateSeedTrailer external)).length+1 := by
      simp only [encodeSteinerGraphSeedAllValuesPacket,List.length_append]
      omega
    exact ⟨run.toEvalsTo,run.steps_le_m.trans fits⟩

private abbrev LateSeedChoices (h : ℕ) := steinerUnaryGraphSeedChoicesMachine h
private instance : Fintype (LateSeedChoices 0).Λ := (LateSeedChoices 0).ΛFin
private instance : Fintype (LateSeedChoices 0).σ := (LateSeedChoices 0).σFin

private inductive LateSeedOriginalLabel where
  | choices (label : (LateSeedChoices 0).Λ)
  | status (label : Unit)
  deriving Fintype

private abbrev LateSeedOriginalRegister := (LateSeedChoices 0).σ × LateSeedRegister
private def lateSeedOriginalInitial : LateSeedOriginalRegister := ((LateSeedChoices 0).initialState, none)
private def lateSeedStatusEntry : LateSeedOriginalLabel := .status ()

private def lateSeedChoicesTag : StackMachineTag LateSeedSymbol LateSeedSymbol (LateSeedChoices 0).Λ
    LateSeedOriginalLabel (LateSeedChoices 0).σ LateSeedOriginalRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister state := (state, none)
  readRegister := Prod.fst
  writeLabel := .choices
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def lateSeedStatusTagging : StackMachineTag LateSeedSymbol LateSeedSymbol Unit LateSeedOriginalLabel
    LateSeedRegister LateSeedOriginalRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister state := ((LateSeedChoices 0).initialState, state)
  readRegister := Prod.snd
  writeLabel := .status
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def lateSeedStatusSlots : Fin 2 ↪ Fin 31 where
  toFun i := ⟨i.val, i.isLt.trans (by decide)⟩
  inj' := fun _ _ equal => Fin.ext (congrArg (Fin.val : Fin 31 → ℕ) equal)

private def lateSeedTaggedStatusCode (state : LateSeedOriginalLabel) :
    StackMachineTag.Program (Fin 2) LateSeedSymbol LateSeedOriginalLabel LateSeedOriginalRegister :=
  match state with
  | .choices _ => halt
  | .status label => lateSeedStatusTagging.statement (LateSeedHost.m label)

private def lateSeedOriginalProgram (h : ℕ) (state : LateSeedOriginalLabel) :
    StackMachineTag.Program (Fin 31) LateSeedSymbol LateSeedOriginalLabel LateSeedOriginalRegister :=
  match state with
  | .choices label => lateSeedChoicesTag.returningStatement lateSeedStatusEntry ((LateSeedChoices h).m label)
  | .status _ => StackIndexEmbedding.statement lateSeedStatusSlots (lateSeedTaggedStatusCode state)

/-- Sample and decode the original finite tape using the original graph.
Then leave the exact late status and payload on stack zero, with the
reversed early field on stack one. -/
abbrev steinerUnaryOriginalLateSeedStatusMachine (h : ℕ) : FinTM2 where
  K := Fin 31
  k₀ := 5
  k₁ := 0
  Γ _ := LateSeedSymbol
  Λ := LateSeedOriginalLabel
  main := .choices (LateSeedChoices 0).main
  σ := LateSeedOriginalRegister
  initialState := lateSeedOriginalInitial
  m := lateSeedOriginalProgram h

private abbrev LateSeedOriginal := steinerUnaryOriginalLateSeedStatusMachine
private def lateSeedOriginalCfg (h : ℕ) (label : Option LateSeedOriginalLabel) (live early : LateSeedWord) :
    (LateSeedOriginal h).Cfg :=
  ⟨label, lateSeedOriginalInitial, fun port => if port = 0 then live else if port = 1 then early else []⟩

/-- The exact original-input output has only the live status and the
early-value archive. -/
def steinerUnaryOriginalLateSeedStatusHalted (h : ℕ) (status : SteinerLateSeedStatus) (live early : LateSeedWord) :
    (steinerUnaryOriginalLateSeedStatusMachine h).Cfg :=
  lateSeedOriginalCfg h none (steinerLateSeedStatusTag status :: live) early

private noncomputable def lateSeedStatusMount (h : ℕ) (state : LateSeedHost.Cfg) : (LateSeedOriginal h).Cfg :=
  StackIndexEmbedding.configuration lateSeedStatusSlots (fun _ => []) (lateSeedStatusTagging.configuration state)

private theorem lateSeedStatusMountExact (h : ℕ) (label : Option Unit) (live early : LateSeedWord) :
    lateSeedStatusMount h (lateSeedCfg label live early) = lateSeedOriginalCfg h (label.map .status) live early := by
  apply congrArg (fun tapes : Fin 31 → LateSeedWord =>
    (⟨label.map .status, lateSeedOriginalInitial, tapes⟩ : (LateSeedOriginal h).Cfg))
  funext port
  change StackIndexEmbedding.tapesAt lateSeedStatusSlots (fun i => (lateSeedTapes live early i).map id)
    (fun _ => []) port = _
  by_cases first : port = 0
  · subst port
    change StackIndexEmbedding.tapesAt lateSeedStatusSlots (fun i => (lateSeedTapes live early i).map id)
      (fun _ => []) (lateSeedStatusSlots 0) = _
    rw [StackIndexEmbedding.tapesAt_image, List.map_id]
    rfl
  by_cases second : port = 1
  · subst port
    change StackIndexEmbedding.tapesAt lateSeedStatusSlots (fun i => (lateSeedTapes live early i).map id)
      (fun _ => []) (lateSeedStatusSlots 1) = _
    rw [StackIndexEmbedding.tapesAt_image, List.map_id]
    rfl
  have outside : ∀ slot, lateSeedStatusSlots slot ≠ port := by
    intro slot equal
    fin_cases slot
    · exact first equal.symm
    · exact second equal.symm
  rw [StackIndexEmbedding.tapesAt_extra _ _ _ outside]
  simp only [first, second, ite_false]

private theorem lateSeedStatusMountStep (h : ℕ) {before after : LateSeedHost.Cfg}
    (step : LateSeedHost.step before = some after) :
    (LateSeedOriginal h).step (lateSeedStatusMount h before) = some (lateSeedStatusMount h after) := by
  have tagged := lateSeedStatusTagging.step_embedded (base := LateSeedHost.m) (host := lateSeedTaggedStatusCode)
    (fun _ => rfl) before
  change TM2.step LateSeedHost.m before = some after at step
  rw [step] at tagged
  change _ = some (lateSeedStatusTagging.configuration after) at tagged
  have embedded := StackIndexEmbedding.step_on lateSeedStatusSlots (base := lateSeedTaggedStatusCode)
    (fun _ => []) (lateSeedStatusTagging.configuration before)
  rw [tagged] at embedded
  rcases before with ⟨label, value, tapes⟩
  cases label with
  | none => contradiction
  | some _ => exact embedded

private theorem lateSeedOriginalBegin (h : ℕ) (input : LateSeedWord) :
    lateSeedChoicesTag.returningConfiguration lateSeedStatusEntry (initList (LateSeedChoices h) input) =
      initList (LateSeedOriginal h) input := by
  apply congrArg (fun tapes : Fin 31 → LateSeedWord =>
    (⟨some (.choices (LateSeedChoices 0).main), lateSeedOriginalInitial, tapes⟩ : (LateSeedOriginal h).Cfg))
  funext port
  change ((initList (LateSeedChoices h) input).stk port).map id = (initList (LateSeedOriginal h) input).stk port
  rw [List.map_id]
  rfl

private theorem lateSeedOriginalHandoff (h : ℕ) (packet : LateSeedWord) :
    lateSeedChoicesTag.returningConfiguration lateSeedStatusEntry (haltList (LateSeedChoices h) packet) =
      lateSeedStatusMount h (initList LateSeedHost packet) := by
  rw [lateSeedInit, lateSeedStatusMountExact]
  apply congrArg (fun tapes : Fin 31 → LateSeedWord =>
    (⟨some lateSeedStatusEntry, lateSeedOriginalInitial, tapes⟩ : (LateSeedOriginal h).Cfg))
  funext port
  change (if port = 0 then packet else []).map id = if port = 0 then packet else if port = 1 then [] else []
  rw [List.map_id]
  simp

/-- Fixed-height transition bound for the original sampler and the
linear scan of its actual output. -/
noncomputable def steinerUnaryOriginalLateSeedStatusClock (h : ℕ) : Polynomial ℕ :=
  Polynomial.X + Polynomial.C (steinerFinTM2PushBound (LateSeedChoices h)+1) *
    steinerUnaryGraphSeedChoicesPolynomial h + Polynomial.C 1

/-- One native run classifies the exact original-tape outcome and
retains the source fields whenever they are present. -/
noncomputable def steinerUnaryOriginalLateSeedStatusMachine_run (h : ℕ) {n : ℕ}
    (rows : List (Fin n × Fin n)) (tape : List Bool) :
    let input := encodeSteinerUnaryGraphSeedStart rows tape
    let answer := steinerUnaryLateSeedStatusAnswer h rows tape
    EvalsToInTime (steinerUnaryOriginalLateSeedStatusMachine h).step (initList (steinerUnaryOriginalLateSeedStatusMachine h) input)
      (some (steinerUnaryOriginalLateSeedStatusHalted h answer.1 answer.2.1 answer.2.2))
      ((steinerUnaryOriginalLateSeedStatusClock h).eval input.length) := by
  intro input answer
  let packet := steinerUnaryGraphSeedChoicesAnswer h rows tape
  let time := steinerUnaryGraphSeedChoicesTime h input.length
  let choices := steinerUnaryGraphSeedChoicesMachine_run h rows tape
  have native : EvalsToInTime (LateSeedChoices h).step (initList (LateSeedChoices h) input)
      (some (haltList (LateSeedChoices h) packet)) time := choices
  have first := lateSeedChoicesTag.evaluationReturning lateSeedStatusEntry
    (base := (LateSeedChoices h).m) (host := lateSeedOriginalProgram h) (fun _ => rfl) native
  rw [lateSeedOriginalBegin h input, lateSeedOriginalHandoff h packet] at first
  let status := steinerUnaryLateSeedStatusMachine_run h rows tape
  have traced := iterate_map_some (base := LateSeedHost.step) (lateSeedStatusMount h)
    (fun move => lateSeedStatusMountStep h move) status.steps status.evals_in_steps
  change _ = some (lateSeedStatusMount h (steinerUnaryLateSeedStatusHalted answer.1 answer.2.1 answer.2.2)) at traced
  have finish : lateSeedStatusMount h (steinerUnaryLateSeedStatusHalted answer.1 answer.2.1 answer.2.2) =
      steinerUnaryOriginalLateSeedStatusHalted h answer.1 answer.2.1 answer.2.2 :=
    lateSeedStatusMountExact h none _ _
  rw [finish] at traced
  have second : EvalsToInTime (LateSeedOriginal h).step (lateSeedStatusMount h (initList LateSeedHost packet))
      (some (steinerUnaryOriginalLateSeedStatusHalted h answer.1 answer.2.1 answer.2.2)) (packet.length+1) :=
    ⟨⟨status.steps, traced⟩, status.steps_le_m⟩
  have combined := EvalsToInTime.trans _ _ _ _ _ _ first second
  have growth : packet.length ≤ input.length+steinerFinTM2PushBound (LateSeedChoices h)*time :=
    steinerFinTM2OutputLength_le (LateSeedChoices h) choices
  refine ⟨combined.toEvalsTo,combined.steps_le_m.trans ?_⟩
  simp only [steinerUnaryOriginalLateSeedStatusClock, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
    Polynomial.eval_C, steinerUnaryGraphSeedChoicesPolynomial_eval, show steinerUnaryGraphSeedChoicesTime h input.length = time from rfl, Nat.add_mul, Nat.one_mul]
  omega

end OnlineReachabilityPreservers
