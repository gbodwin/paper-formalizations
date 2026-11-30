import OnlineReachabilityPreservers.SteinerUnaryForestNormalizeRoundMachine

/-! Run and normalize the early round from its original encoded context alone. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev CanonicalRoundSymbol := SteinerForestScheduledLegEndpointSymbol
private abbrev CanonicalRoundWorker (h : ℕ) := steinerUnaryForestOriginalRoundFromContextMachine h
private abbrev CanonicalRoundNormalizer := steinerUnaryForestNormalizeRoundMachine
private abbrev CanonicalRoundWorkerLabel := (CanonicalRoundWorker 0).Λ
private abbrev CanonicalRoundWorkerRegister := (CanonicalRoundWorker 0).σ

private instance : DecidableEq SteinerForestRoundingJobLegSymbol :=
  inferInstanceAs (DecidableEq (Bool ⊕ (SteinerUnaryRoundingRowSymbol ⊕ SteinerSeedLowCellLookupSymbol)))
private instance : DecidableEq SteinerForestOriginalTierPacketSymbol :=
  inferInstanceAs (DecidableEq (Unit ⊕ (SteinerForestOriginalRankedTierSymbol ⊕ SteinerSeedLowCellLookupSymbol)))
private instance : DecidableEq SteinerForestScheduledJobChoiceSymbol :=
  inferInstanceAs (DecidableEq (Option SteinerForestScheduledTierOutcome ⊕ SteinerForestScheduledTierFrameSymbol))
private instance : DecidableEq SteinerGraphSeedStartSymbol :=
  inferInstanceAs (DecidableEq (Unit ⊕ (Bool ⊕ (Bool ⊕ Option Bool))))
private instance : Fintype CanonicalRoundSymbol := (CanonicalRoundWorker 0).Γk₀Fin
private instance : Fintype CanonicalRoundWorkerLabel := (CanonicalRoundWorker 0).ΛFin
private instance : Fintype CanonicalRoundWorkerRegister := (CanonicalRoundWorker 0).σFin
private instance : Fintype CanonicalRoundNormalizer.Λ := CanonicalRoundNormalizer.ΛFin
private instance : Fintype CanonicalRoundNormalizer.σ := CanonicalRoundNormalizer.σFin

private def canonicalRoundGraphWire (atom : SteinerUnaryCappedRowsSymbol) : CanonicalRoundSymbol :=
  Sum.inr (Sum.inl (Sum.inr (Sum.inr atom)))
private def canonicalRoundBoundary : CanonicalRoundSymbol := Sum.inl ()
private def canonicalRoundVertex : SteinerUnaryCappedRowsSymbol := Sum.inr (some true)
private def canonicalRoundGraphEnd : SteinerUnaryCappedRowsSymbol := Sum.inr none
private def canonicalRoundCountWord (n : ℕ) : List CanonicalRoundSymbol :=
  List.replicate n (canonicalRoundGraphWire canonicalRoundVertex)
private def canonicalRoundStatus (status : SteinerForestScheduledTierOutcome) : CanonicalRoundSymbol :=
  Sum.inr (Sum.inr (Sum.inl (some status)))

/-- A successful early round returns its expanded graph in canonical native order. -/
def steinerForestCanonicalRoundGraphWord {n : ℕ} (arcs : Arcs (Fin n)) :
    List SteinerForestScheduledLegEndpointSymbol :=
  canonicalRoundStatus .finished::(encodeSteinerUnaryGraphHopCodes (steinerPresentArcQueries arcs)).map canonicalRoundGraphWire

/-- Splitting the actual graph field recovers exactly the vertex count, including isolates. -/
private theorem canonicalRoundCountSplit {n : ℕ} (h : ℕ)
    (graph arrivals : List (Fin n × Fin n)) (tape : List Bool) :
    let context := steinerForestOriginalScheduledRoundContext h graph arrivals tape
    ∃ leading delimiter suffix, context = leading++delimiter::suffix ∧
      leading.filterMap steinerForestOriginalScheduledJobGraphAtom = List.replicate n canonicalRoundVertex ∧
      steinerForestOriginalScheduledJobGraphAtom delimiter = some canonicalRoundGraphEnd := by
  intro context
  have word := steinerForestOriginalScheduledRoundContext_graph h graph arrivals tape
  change context.filterMap steinerForestOriginalScheduledJobGraphAtom = _ at word
  simp only [encodeSteinerUnaryGraphHopCodes,encodeSteinerUnaryGraphQueryFrame,encodeSteinerUnaryArcEnumerationInput,
    List.map_append,List.map_cons,List.map_replicate] at word
  obtain ⟨before,after,shape,count,remainder⟩ := List.filterMap_eq_append_iff.mp word
  obtain ⟨skipped,delimiter,suffix,split,empty,mark,_⟩ := List.filterMap_eq_cons_iff.mp remainder
  refine ⟨before++skipped,delimiter,suffix,?_,?_,mark⟩
  · rw [shape,split,List.append_assoc]
  · rw [List.filterMap_append,count,List.filterMap_eq_nil_iff.mpr empty,List.append_nil]
    rfl

private inductive CanonicalRoundLabel where
  | scan | restore | prepend | frame | finish
  | round (label : CanonicalRoundWorkerLabel)
  | normalize (label : CanonicalRoundNormalizer.Λ)
  deriving Fintype

private abbrev CanonicalRoundRegister :=
  Option CanonicalRoundSymbol × CanonicalRoundWorkerRegister × CanonicalRoundNormalizer.σ
private abbrev CanonicalRoundCode :=
  StackMachineTag.Program (Fin 101) CanonicalRoundSymbol CanonicalRoundLabel CanonicalRoundRegister

private def canonicalRoundRegister (seen : Option CanonicalRoundSymbol) : CanonicalRoundRegister :=
  (seen,(CanonicalRoundWorker 0).initialState,CanonicalRoundNormalizer.initialState)
private def canonicalRoundInitial := canonicalRoundRegister none
private def canonicalRoundRoundEntry : CanonicalRoundLabel := .round (CanonicalRoundWorker 0).main
private def canonicalRoundNormalizeEntry : CanonicalRoundLabel := .normalize CanonicalRoundNormalizer.main
private def canonicalRoundWorkerSlots : Fin 99 ↪ Fin 101 := Fin.castLEEmb (by decide)
private def canonicalRoundNormalizerSlots : Fin 13 ↪ Fin 101 := Fin.castLEEmb (by decide)

private def canonicalRoundWorkerTag : StackMachineTag CanonicalRoundSymbol CanonicalRoundSymbol
    CanonicalRoundWorkerLabel CanonicalRoundLabel CanonicalRoundWorkerRegister CanonicalRoundRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister r := (none,r,CanonicalRoundNormalizer.initialState)
  readRegister r := r.2.1
  writeLabel := .round
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def canonicalRoundNormalizerTag : StackMachineTag CanonicalRoundSymbol CanonicalRoundSymbol
    CanonicalRoundNormalizer.Λ CanonicalRoundLabel CanonicalRoundNormalizer.σ CanonicalRoundRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister r := (none,(CanonicalRoundWorker 0).initialState,r)
  readRegister r := r.2.2
  writeLabel := .normalize
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def canonicalRoundMove (source : Fin 101) (apart : source ≠ 0) (again after : CanonicalRoundLabel) :
    StackPrefixMove (Fin 101) CanonicalRoundSymbol CanonicalRoundLabel CanonicalRoundRegister where
  source := source
  destination := 0
  apart := apart
  delimiter := none
  insert := []
  again := again
  after := some after
  initial := canonicalRoundInitial
  record := canonicalRoundRegister
  read := Prod.fst
  read_record _ := rfl

private def canonicalRoundRestore := canonicalRoundMove 99 (by decide) .restore canonicalRoundRoundEntry
private def canonicalRoundFrame := canonicalRoundMove 100 (by decide) .frame canonicalRoundNormalizeEntry
private def canonicalRoundNext (label : CanonicalRoundLabel) : CanonicalRoundCode :=
  load (fun _ => canonicalRoundInitial) (goto fun _ => label)

/-- Only graph-tagged symbols before the first graph terminator can contribute to the header. -/
private def canonicalRoundGraphPart (r : CanonicalRoundRegister) : Option SteinerUnaryCappedRowsSymbol :=
  r.1.bind steinerForestOriginalScheduledJobGraphAtom

private def canonicalRoundAtEnd : Option SteinerUnaryCappedRowsSymbol → Bool
  | some (.inr none) => true
  | _ => false

private def canonicalRoundAtVertex : Option SteinerUnaryCappedRowsSymbol → Bool
  | some (.inr (some true)) => true
  | _ => false

private def canonicalRoundProgram (h : ℕ) : CanonicalRoundLabel → CanonicalRoundCode
  | .scan => pop 0 (fun _ => canonicalRoundRegister) <|
      branch (fun r => r.1.isSome)
        (push 99 (fun r => r.1.getD default) <|
          branch (canonicalRoundAtEnd ∘ canonicalRoundGraphPart)
            (canonicalRoundNext .restore)
            (branch (canonicalRoundAtVertex ∘ canonicalRoundGraphPart)
              (push 100 (fun _ => canonicalRoundGraphWire canonicalRoundVertex) (canonicalRoundNext .scan))
              (canonicalRoundNext .scan)))
        (canonicalRoundNext .restore)
  | .restore => canonicalRoundRestore.code
  | .round label => StackIndexEmbedding.statement canonicalRoundWorkerSlots
      (canonicalRoundWorkerTag.returningStatement .prepend ((CanonicalRoundWorker h).m label))
  | .prepend => push 0 (fun _ => canonicalRoundBoundary) (canonicalRoundNext .frame)
  | .frame => canonicalRoundFrame.code
  | .normalize label => StackIndexEmbedding.statement canonicalRoundNormalizerSlots
      (canonicalRoundNormalizerTag.returningStatement .finish (CanonicalRoundNormalizer.m label))
  | .finish => halt

/-- Recover the vertex header natively, run the complete original round, and normalize its graph. -/
abbrev steinerUnaryForestOriginalCanonicalRoundMachine (h : ℕ) : FinTM2 where
  K := Fin 101
  k₀ := 0
  k₁ := 0
  Γ _ := CanonicalRoundSymbol
  Λ := CanonicalRoundLabel
  σ := CanonicalRoundRegister
  m := canonicalRoundProgram h
  main := .scan
  initialState := canonicalRoundInitial

private abbrev CanonicalRoundHost := steinerUnaryForestOriginalCanonicalRoundMachine

private noncomputable def canonicalRoundNormalizeBound (h : ℕ) : Polynomial ℕ :=
  Polynomial.X+steinerUnaryForestOriginalRoundFromContextSize h+Polynomial.C 1

/-- Both mounted machines and the transfers have a polynomial bound at fixed height. -/
noncomputable def steinerUnaryForestOriginalCanonicalRoundClock (h : ℕ) : Polynomial ℕ :=
  steinerUnaryForestOriginalRoundFromContextClock h+
    steinerUnaryForestNormalizeRoundClock.comp (canonicalRoundNormalizeBound h)+
    Polynomial.C 3*Polynomial.X+Polynomial.C 4

private def canonicalRoundTapes (active saved held : List CanonicalRoundSymbol) :
    Fin 101 → List CanonicalRoundSymbol :=
  Function.update (Function.update (Function.update (fun _ => []) 100 held) 99 saved) 0 active

private def canonicalRoundCfg (h : ℕ) (label : Option CanonicalRoundLabel)
    (active saved held : List CanonicalRoundSymbol) : (CanonicalRoundHost h).Cfg :=
  ⟨label,canonicalRoundInitial,canonicalRoundTapes active saved held⟩

private abbrev CanonicalRoundRun {h : ℕ} (a b : (CanonicalRoundHost h).Cfg) (time : ℕ) :=
  EvalsToInTime (CanonicalRoundHost h).step a (some b) time

private def canonicalRoundThen {h : ℕ} {a b c : (CanonicalRoundHost h).Cfg} {x y : ℕ}
    (first : CanonicalRoundRun (h := h) a b x) (second : CanonicalRoundRun (h := h) b c y) :
    CanonicalRoundRun (h := h) a c (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ first second

private def canonicalRoundTick {h : ℕ} {a b : (CanonicalRoundHost h).Cfg}
    (step : (CanonicalRoundHost h).step a = some b) : CanonicalRoundRun (h := h) a b 1 :=
  ⟨⟨1,step⟩,le_rfl⟩

private theorem canonicalRoundReadActive (active saved held : List CanonicalRoundSymbol) :
    canonicalRoundTapes active saved held 0 = active := Function.update_self ..

private theorem canonicalRoundReadSaved (active saved held : List CanonicalRoundSymbol) :
    canonicalRoundTapes active saved held 99 = saved := by
  simp only [canonicalRoundTapes,Function.update_of_ne (by decide : (99 : Fin 101) ≠ 0),Function.update_self]

private theorem canonicalRoundReadHeld (active saved held : List CanonicalRoundSymbol) :
    canonicalRoundTapes active saved held 100 = held := by
  simp only [canonicalRoundTapes,Function.update_of_ne (by decide : (100 : Fin 101) ≠ 0),
    Function.update_of_ne (by decide : (100 : Fin 101) ≠ 99),Function.update_self]

private theorem canonicalRoundSetActive (active saved held word : List CanonicalRoundSymbol) :
    Function.update (canonicalRoundTapes active saved held) 0 word = canonicalRoundTapes word saved held := by
  simp only [canonicalRoundTapes,Function.update_idem]

private theorem canonicalRoundSetSaved (active saved held word : List CanonicalRoundSymbol) :
    Function.update (canonicalRoundTapes active saved held) 99 word = canonicalRoundTapes active word held := by
  unfold canonicalRoundTapes
  rw [Function.update_comm (by decide : (0 : Fin 101) ≠ 99),Function.update_idem]

private theorem canonicalRoundSetHeld (active saved held word : List CanonicalRoundSymbol) :
    Function.update (canonicalRoundTapes active saved held) 100 word = canonicalRoundTapes active saved word := by
  unfold canonicalRoundTapes
  rw [Function.update_comm (by decide : (0 : Fin 101) ≠ 100),
    Function.update_comm (by decide : (99 : Fin 101) ≠ 100),Function.update_idem]

private theorem canonicalRoundSingleton (h : ℕ) (label : Option CanonicalRoundLabel) (word : List CanonicalRoundSymbol) :
    canonicalRoundCfg h label word [] [] = ⟨label,canonicalRoundInitial,fun slot => if slot = 0 then word else []⟩ := by
  apply congrArg (TM2.Cfg.mk label canonicalRoundInitial)
  rw [canonicalRoundTapes,Function.update_eq_self,Function.update_eq_self]
  funext slot
  exact Function.update_apply (fun _ : Fin 101 => []) 0 word slot

private def canonicalRoundScanRun (h : ℕ) (leading : List CanonicalRoundSymbol)
    (delimiter : CanonicalRoundSymbol) (suffix saved held : List CanonicalRoundSymbol) (n : ℕ)
    (count : leading.filterMap steinerForestOriginalScheduledJobGraphAtom = List.replicate n canonicalRoundVertex)
    (mark : steinerForestOriginalScheduledJobGraphAtom delimiter = some canonicalRoundGraphEnd) :
    CanonicalRoundRun (h := h) (canonicalRoundCfg h (some .scan) (leading++delimiter::suffix) saved held)
      (canonicalRoundCfg h (some .restore) suffix ((leading++[delimiter]).reverse++saved)
        (canonicalRoundCountWord n++held)) (leading.length+1) := by
  induction leading generalizing n saved held with
  | nil =>
    have zero : n = 0 := by
      have measured := congrArg List.length count
      simpa only [List.filterMap_nil,List.length_nil,List.length_replicate,eq_comm] using measured
    subst n
    simp only [List.nil_append,List.reverse_cons,List.reverse_nil,List.singleton_append,canonicalRoundCountWord,
      List.replicate_zero,List.length_nil,Nat.zero_add]
    apply canonicalRoundTick
    change some (TM2.stepAux (canonicalRoundProgram h .scan) canonicalRoundInitial
      (canonicalRoundTapes (delimiter::suffix) saved held)) = _
    simp only [canonicalRoundProgram,TM2.stepAux,canonicalRoundReadActive,List.head?_cons,List.tail_cons,
      canonicalRoundRegister,canonicalRoundGraphPart,Function.comp_apply,Option.bind_some,Option.isSome_some,
      Option.getD_some,mark,Bool.cond_true,canonicalRoundSetActive,canonicalRoundReadSaved,canonicalRoundSetSaved]
    rfl
  | cons token leading ih =>
    let rest := leading++delimiter::suffix
    cases hit : steinerForestOriginalScheduledJobGraphAtom token with
    | none =>
      simp only [List.filterMap_cons_none hit] at count
      have tick : CanonicalRoundRun (h := h) (canonicalRoundCfg h (some .scan) (token::rest) saved held)
          (canonicalRoundCfg h (some .scan) rest (token::saved) held) 1 := by
        apply canonicalRoundTick
        change some (TM2.stepAux (canonicalRoundProgram h .scan) canonicalRoundInitial
          (canonicalRoundTapes (token::rest) saved held)) = _
        simp only [canonicalRoundProgram,TM2.stepAux,canonicalRoundReadActive,List.head?_cons,List.tail_cons,
          canonicalRoundRegister,canonicalRoundGraphPart,Function.comp_apply,Option.bind_some,Option.isSome_some,
          Option.getD_some,hit,Bool.cond_true,canonicalRoundSetActive,canonicalRoundReadSaved,canonicalRoundSetSaved]
        rfl
      simpa only [rest,List.cons_append,List.reverse_cons,List.append_assoc,List.singleton_append,
        List.length_cons,List.nil_append,Nat.add_comm] using canonicalRoundThen tick (ih (token::saved) held n count)
    | some atom =>
      cases n with
      | zero => simp only [List.filterMap_cons_some hit,List.replicate_zero,List.cons_ne_nil] at count
      | succ n =>
        simp only [List.filterMap_cons_some hit,List.replicate_succ,List.cons.injEq] at count
        obtain ⟨rfl,count⟩ := count
        let vertex := canonicalRoundGraphWire canonicalRoundVertex
        have tick : CanonicalRoundRun (h := h) (canonicalRoundCfg h (some .scan) (token::rest) saved held)
            (canonicalRoundCfg h (some .scan) rest (token::saved) (vertex::held)) 1 := by
          apply canonicalRoundTick
          change some (TM2.stepAux (canonicalRoundProgram h .scan) canonicalRoundInitial
            (canonicalRoundTapes (token::rest) saved held)) = _
          simp only [canonicalRoundProgram,TM2.stepAux,canonicalRoundReadActive,List.head?_cons,List.tail_cons,
            canonicalRoundRegister,canonicalRoundGraphPart,Function.comp_apply,Option.bind_some,Option.isSome_some,
            Option.getD_some,hit,Bool.cond_true,canonicalRoundAtEnd,canonicalRoundAtVertex,canonicalRoundVertex,Bool.cond_false,
            canonicalRoundSetActive,canonicalRoundReadSaved,canonicalRoundSetSaved,canonicalRoundReadHeld,canonicalRoundSetHeld]
          rfl
        have savedCount : canonicalRoundCountWord n++vertex::held = canonicalRoundCountWord (n+1)++held := by
          simp only [canonicalRoundCountWord,List.replicate_succ',List.append_assoc,List.singleton_append,vertex]
        have run := canonicalRoundThen tick (ih (token::saved) (vertex::held) n count)
        rw [savedCount] at run
        simpa only [rest,List.cons_append,List.reverse_cons,List.append_assoc,List.singleton_append,
          List.length_cons,List.nil_append,Nat.add_comm] using run

private def canonicalRoundRestoreRun (h : ℕ) (front suffix held : List CanonicalRoundSymbol) :
    CanonicalRoundRun (h := h) (canonicalRoundCfg h (some .restore) suffix front.reverse held)
      (canonicalRoundCfg h (some canonicalRoundRoundEntry) (front++suffix) [] held) (front.length+1) := by
  let tapes := canonicalRoundTapes suffix front.reverse held
  have run := canonicalRoundRestore.runAll (host := canonicalRoundProgram h) rfl front.reverse tapes rfl rfl
  have after : canonicalRoundRestore.afterTapes front.reverse [] tapes =
      canonicalRoundTapes (front++suffix) [] held := by
    change Function.update (Function.update tapes 0 ([]++front.reverse.reverse++suffix)) 99 [] = _
    simp only [tapes,List.nil_append,List.reverse_reverse,canonicalRoundSetActive,canonicalRoundSetSaved]
  rwa [after,List.length_reverse] at run

private theorem canonicalRoundHeldOnly (held : List CanonicalRoundSymbol) :
    canonicalRoundTapes [] [] held = Function.update (fun _ => []) 100 held := by
  funext i
  by_cases same : i = 100
  · subst i
    rw [canonicalRoundReadHeld,Function.update_self]
  · simp [canonicalRoundTapes,Function.update_apply,same]

private noncomputable def canonicalRoundWorkerRun (h : ℕ) {input output : List CanonicalRoundSymbol} {time : ℕ}
    (native : TM2OutputsInTime (CanonicalRoundWorker h) input (some output) time) (held : List CanonicalRoundSymbol) :
    CanonicalRoundRun (h := h) (canonicalRoundCfg h (some canonicalRoundRoundEntry) input [] held)
      (canonicalRoundCfg h (some .prepend) output [] held) time := by
  let extra := canonicalRoundTapes [] [] held
  have empty (slot : Fin 99) : extra (canonicalRoundWorkerSlots slot) = [] := by
    change canonicalRoundTapes [] [] held (canonicalRoundWorkerSlots slot) = []
    rw [canonicalRoundHeldOnly]
    apply Function.update_of_ne
    intro eq
    have value : slot.val = 100 := congrArg Fin.val eq
    omega
  have begin := StackIndexEmbedding.mountedReturn_singleton canonicalRoundWorkerSlots canonicalRoundWorkerTag .prepend
    extra empty rfl (initList (CanonicalRoundWorker h) input) 0 input canonicalRoundRoundEntry canonicalRoundInitial
    rfl rfl (fun _ => rfl)
  have finish := StackIndexEmbedding.mountedReturn_singleton canonicalRoundWorkerSlots canonicalRoundWorkerTag .prepend
    extra empty rfl (haltList (CanonicalRoundWorker h) output) 0 output .prepend canonicalRoundInitial rfl rfl (fun _ => rfl)
  have run := StackIndexEmbedding.mountedReturn_run canonicalRoundWorkerSlots canonicalRoundWorkerTag .prepend extra
    (base := (CanonicalRoundWorker h).m) (host := canonicalRoundProgram h) (fun _ => rfl) native
  rw [begin,finish,show canonicalRoundWorkerSlots 0 = 0 from rfl,canonicalRoundSetActive,canonicalRoundSetActive] at run
  exact run

private theorem canonicalRoundFrameWord (n : ℕ) (reply : List CanonicalRoundSymbol) :
    encodeSteinerForestNormalizeRound n reply = canonicalRoundCountWord n++canonicalRoundBoundary::reply := by
  simp only [encodeSteinerForestNormalizeRound,encodeSteinerUnaryArcEnumerationInput,List.map_replicate,
    canonicalRoundCountWord]
  rfl

private def canonicalRoundFrameRun (h n : ℕ) (reply : List CanonicalRoundSymbol) :
    CanonicalRoundRun (h := h) (canonicalRoundCfg h (some .prepend) reply [] (canonicalRoundCountWord n))
      (canonicalRoundCfg h (some canonicalRoundNormalizeEntry) (encodeSteinerForestNormalizeRound n reply) [] []) (n+2) := by
  let held := canonicalRoundCountWord n
  let live := canonicalRoundBoundary::reply
  have tick : CanonicalRoundRun (h := h) (canonicalRoundCfg h (some .prepend) reply [] held)
      (canonicalRoundCfg h (some .frame) live [] held) 1 := by
    apply canonicalRoundTick
    apply congrArg some
    apply congrArg (TM2.Cfg.mk (some CanonicalRoundLabel.frame) canonicalRoundInitial)
    rw [canonicalRoundReadActive,canonicalRoundSetActive]
  have run := canonicalRoundFrame.runAll (host := canonicalRoundProgram h) rfl held (canonicalRoundTapes live [] held)
    (canonicalRoundReadHeld live [] held) rfl
  have after : canonicalRoundFrame.afterTapes held [] (canonicalRoundTapes live [] held) =
      canonicalRoundTapes (encodeSteinerForestNormalizeRound n reply) [] [] := by
    change Function.update (Function.update (canonicalRoundTapes live [] held) 0 ([]++held.reverse++live)) 100 [] = _
    simp only [List.nil_append,canonicalRoundFrameWord,canonicalRoundSetActive,canonicalRoundSetHeld,held,live,
      canonicalRoundCountWord,List.reverse_replicate]
  have measured : held.length = n := List.length_replicate ..
  rw [after,measured] at run
  have moved : CanonicalRoundRun (h := h) (canonicalRoundCfg h (some .frame) live [] held)
      (canonicalRoundCfg h (some canonicalRoundNormalizeEntry) (encodeSteinerForestNormalizeRound n reply) [] []) (n+1) := run
  simpa only [show 1+(n+1) = n+2 by omega] using canonicalRoundThen tick moved

private noncomputable def canonicalRoundNormalizeRun (h : ℕ) {input output : List CanonicalRoundSymbol} {time : ℕ}
    (native : TM2OutputsInTime CanonicalRoundNormalizer input (some output) time) :
    CanonicalRoundRun (h := h) (canonicalRoundCfg h (some canonicalRoundNormalizeEntry) input [] [])
      (canonicalRoundCfg h none output [] []) (time+1) := by
  let extra := canonicalRoundTapes [] [] []
  have empty (slot : Fin 13) : extra (canonicalRoundNormalizerSlots slot) = [] := by
    change canonicalRoundTapes [] [] [] (canonicalRoundNormalizerSlots slot) = []
    simp only [canonicalRoundTapes,Function.update_eq_self]
  have begin := StackIndexEmbedding.mountedReturn_singleton canonicalRoundNormalizerSlots canonicalRoundNormalizerTag .finish
    extra empty rfl (initList CanonicalRoundNormalizer input) 0 input canonicalRoundNormalizeEntry canonicalRoundInitial
    rfl rfl (fun _ => rfl)
  have finish := StackIndexEmbedding.mountedReturn_singleton canonicalRoundNormalizerSlots canonicalRoundNormalizerTag .finish
    extra empty rfl (haltList CanonicalRoundNormalizer output) 0 output .finish canonicalRoundInitial rfl rfl (fun _ => rfl)
  have run := StackIndexEmbedding.mountedReturn_run canonicalRoundNormalizerSlots canonicalRoundNormalizerTag .finish extra
    (base := CanonicalRoundNormalizer.m) (host := canonicalRoundProgram h) (fun _ => rfl) native
  rw [begin,finish,show canonicalRoundNormalizerSlots 0 = 0 from rfl,canonicalRoundSetActive,canonicalRoundSetActive] at run
  have halt : CanonicalRoundRun (h := h) (canonicalRoundCfg h (some .finish) output [] [])
      (canonicalRoundCfg h none output [] []) 1 := canonicalRoundTick (h := h) rfl
  exact canonicalRoundThen run halt

private theorem canonicalRoundMonotone (p : Polynomial ℕ) : Monotone p.eval := by
  intro a b fits
  change p.eval a ≤ p.eval b
  rw [Polynomial.eval_eq_sum_range,Polynomial.eval_eq_sum_range]
  exact Finset.sum_le_sum fun _ _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left fits _)

set_option maxHeartbeats 1200000 in
private noncomputable def canonicalRoundCompose (h : ℕ) {n : ℕ}
    (graph arrivals : List (Fin n × Fin n)) (tape : List Bool) (reply output : List CanonicalRoundSymbol)
    (work : let context := steinerForestOriginalScheduledRoundContext h graph arrivals tape
      TM2OutputsInTime (CanonicalRoundWorker h) context (some reply)
        ((steinerUnaryForestOriginalRoundFromContextClock h).eval context.length))
    (normalize : let framed := encodeSteinerForestNormalizeRound n reply
      TM2OutputsInTime CanonicalRoundNormalizer framed (some output) (steinerUnaryForestNormalizeRoundClock.eval framed.length)) :
    let context := steinerForestOriginalScheduledRoundContext h graph arrivals tape
    TM2OutputsInTime (CanonicalRoundHost h) context (some output)
      ((steinerUnaryForestOriginalCanonicalRoundClock h).eval context.length) := by
  classical
  let context := steinerForestOriginalScheduledRoundContext h graph arrivals tape
  let framed := encodeSteinerForestNormalizeRound n reply
  let split := canonicalRoundCountSplit h graph arrivals tape
  let leading := Classical.choose split
  let outside := Classical.choose_spec split
  let delimiter := Classical.choose outside
  let remain := Classical.choose_spec outside
  let suffix := Classical.choose remain
  have spec := Classical.choose_spec remain
  have shape : context = leading++delimiter::suffix := spec.1
  have count : leading.filterMap steinerForestOriginalScheduledJobGraphAtom = List.replicate n canonicalRoundVertex := spec.2.1
  have mark : steinerForestOriginalScheduledJobGraphAtom delimiter = some canonicalRoundGraphEnd := spec.2.2
  have scan := canonicalRoundScanRun h leading delimiter suffix [] [] n count mark
  simp only [List.append_nil] at scan
  rw [← shape] at scan
  have restore := canonicalRoundRestoreRun h (leading++[delimiter]) suffix (canonicalRoundCountWord n)
  rw [List.append_assoc,List.singleton_append,← shape] at restore
  have worker := canonicalRoundWorkerRun h work (canonicalRoundCountWord n)
  have frame := canonicalRoundFrameRun h n reply
  have finish := canonicalRoundNormalizeRun h normalize
  have run := canonicalRoundThen (canonicalRoundThen (canonicalRoundThen (canonicalRoundThen scan restore) worker) frame) finish
  rw [canonicalRoundSingleton,canonicalRoundSingleton] at run
  have prefixFits : leading.length+1 ≤ context.length := by
    rw [shape,List.length_append,List.length_cons]
    omega
  have countFits : n ≤ leading.length := by
    have le := List.length_filterMap_le steinerForestOriginalScheduledJobGraphAtom leading
    rwa [count,List.length_replicate] at le
  have replyFits : reply.length ≤ (steinerUnaryForestOriginalRoundFromContextSize h).eval context.length := by
    simpa only [steinerUnaryForestOriginalRoundFromContextSize,Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_mul,Polynomial.eval_C]
      using steinerFinTM2OutputLength_le (CanonicalRoundWorker h) work
  have framedLength : framed.length = n+1+reply.length := by
    simp only [framed,canonicalRoundFrameWord,canonicalRoundCountWord,List.length_append,List.length_replicate,List.length_cons]
    omega
  have framedFits : framed.length ≤ (canonicalRoundNormalizeBound h).eval context.length := by
    simp only [framedLength,canonicalRoundNormalizeBound,Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_C]
    omega
  have clock := canonicalRoundMonotone steinerUnaryForestNormalizeRoundClock framedFits
  change steinerUnaryForestNormalizeRoundClock.eval framed.length ≤
    steinerUnaryForestNormalizeRoundClock.eval ((canonicalRoundNormalizeBound h).eval context.length) at clock
  refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
  change leading.length+1+((leading++[delimiter]).length+1)+
    (steinerUnaryForestOriginalRoundFromContextClock h).eval context.length+(n+2)+
    (steinerUnaryForestNormalizeRoundClock.eval framed.length+1) ≤
      (steinerUnaryForestOriginalCanonicalRoundClock h).eval context.length
  simp only [steinerUnaryForestOriginalCanonicalRoundClock,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,
    Polynomial.eval_X,Polynomial.eval_comp,List.length_append,List.length_cons,List.length_nil]
  omega

private noncomputable def canonicalRoundDecode {n : ℕ} (h : ℕ) (graph : List (Fin n × Fin n)) (tape : List Bool) :=
  decodeCompleteSteinerSeed graph.toFinset h
    (finSteinerEarlyCoordinateIndexWithWordWork graph.toFinset h ((forestScale graph.toFinset h).log2+1) rfl)
    (finSteinerVertexIndex n) (steinerArcIndex graph.toFinset) (tape.take (steinerBitBudget graph.toFinset h))

/-- A complete native decode returns exactly the paper's expanded rounding graph on this prefix. -/
noncomputable def steinerUnaryForestOriginalCanonicalRoundMachine_run_decoded {n : ℕ} (h : ℕ)
    (graph arrivals : List (Fin n × Fin n)) (tape : List Bool)
    (enough : steinerBitBudget graph.toFinset h ≤ tape.length) {decoded}
    (read : decodeCompleteSteinerSeed graph.toFinset h
      (finSteinerEarlyCoordinateIndexWithWordWork graph.toFinset h ((forestScale graph.toFinset h).log2+1) rfl)
      (finSteinerVertexIndex n) (steinerArcIndex graph.toFinset) (tape.take (steinerBitBudget graph.toFinset h)) = some decoded) :
    let context := steinerForestOriginalScheduledRoundContext h graph arrivals tape
    let rounded := expandHeightForest graph.toFinset (earlyMetricAt graph.toFinset h arrivals decoded.1.1)
    TM2OutputsInTime (CanonicalRoundHost h) context (some (steinerForestCanonicalRoundGraphWord rounded))
      ((steinerUnaryForestOriginalCanonicalRoundClock h).eval context.length) := by
  intro context rounded
  let jobs := steinerForestOriginalRoundingJobs h graph.toFinset
  let rows := jobs.attach.flatMap fun job =>
    steinerForestOriginalRoundingJobRoute h graph.toFinset arrivals decoded.1.1 job.val job.property
  have first := steinerUnaryForestOriginalRoundFromContextMachine_run_decoded h graph arrivals tape enough read
  have last := steinerUnaryForestNormalizeRoundMachine_run_finished rows
  have graphWord : steinerForestNormalizeRoundAnswer rows = steinerForestCanonicalRoundGraphWord rounded :=
    steinerForestNormalizeRoundAnswer_source h graph arrivals decoded.1.1
  rw [graphWord] at last
  exact canonicalRoundCompose h graph arrivals tape _ _ first last

private noncomputable def canonicalRoundAnswerFor {n : ℕ} (h : ℕ)
    (graph arrivals : List (Fin n × Fin n)) (tape : List Bool) :
    List {job // job ∈ steinerForestOriginalRoundingJobs h graph.toFinset} → List CanonicalRoundSymbol
  | [] => steinerForestCanonicalRoundGraphWord (∅ : Arcs (Fin n))
  | _::rest =>
    let short (kind : SteinerForestScheduledTierOutcome) :=
      steinerForestScheduledJobRouteRowsAnswer [] [] kind (steinerForestScheduledJobDispatchContinuation n (rest.map Subtype.val))
    if tape.length < steinerBitBudget graph.toFinset h then short .sampleShort
    else match canonicalRoundDecode h graph tape with
      | none => short .decodeShort
      | some decoded => steinerForestCanonicalRoundGraphWord (expandHeightForest graph.toFinset
          (earlyMetricAt graph.toFinset h arrivals decoded.1.1))

/-- The normalized original round handles no jobs and both kinds of seed shortage exactly. -/
noncomputable def steinerForestOriginalCanonicalRoundAnswer {n : ℕ} (h : ℕ)
    (graph arrivals : List (Fin n × Fin n)) (tape : List Bool) : List SteinerForestScheduledLegEndpointSymbol :=
  canonicalRoundAnswerFor h graph arrivals tape (steinerForestOriginalRoundingJobs h graph.toFinset).attach

set_option maxHeartbeats 1200000 in
/-- The native round has the exact source graph or exact exhaustion reply on every finite tape. -/
noncomputable def steinerUnaryForestOriginalCanonicalRoundMachine_run {n : ℕ} (h : ℕ)
    (graph arrivals : List (Fin n × Fin n)) (tape : List Bool) :
    let context := steinerForestOriginalScheduledRoundContext h graph arrivals tape
    TM2OutputsInTime (CanonicalRoundHost h) context (some (steinerForestOriginalCanonicalRoundAnswer h graph arrivals tape))
      ((steinerUnaryForestOriginalCanonicalRoundClock h).eval context.length) := by
  intro context
  let jobs := steinerForestOriginalRoundingJobs h graph.toFinset
  have first := steinerUnaryForestOriginalRoundFromContextMachine_run h graph arrivals tape
  change TM2OutputsInTime (CanonicalRoundWorker h) context
    (some (steinerForestOriginalScheduledRoundCollect h graph arrivals tape jobs.attach []))
    ((steinerUnaryForestOriginalRoundFromContextClock h).eval context.length) at first
  change TM2OutputsInTime (CanonicalRoundHost h) context
    (some (canonicalRoundAnswerFor h graph arrivals tape jobs.attach))
    ((steinerUnaryForestOriginalCanonicalRoundClock h).eval context.length)
  cases listed : jobs.attach with
  | nil =>
    simp only [canonicalRoundAnswerFor]
    rw [listed,steinerForestOriginalScheduledRoundCollect] at first
    exact canonicalRoundCompose h graph arrivals tape _ _ first
      (steinerUnaryForestNormalizeRoundMachine_run_finished ([] : List (Fin n × Fin n)))
  | cons job rest =>
    simp only [canonicalRoundAnswerFor]
    rw [listed,steinerForestOriginalScheduledRoundCollect] at first
    let later := steinerForestScheduledJobDispatchContinuation n (rest.map Subtype.val)
    have short (kind : SteinerForestScheduledTierOutcome) (different : kind ≠ .finished)
        (live : TM2OutputsInTime (CanonicalRoundWorker h) context
          (some (steinerForestScheduledJobRouteRowsAnswer [] [] kind later))
          ((steinerUnaryForestOriginalRoundFromContextClock h).eval context.length)) :
        TM2OutputsInTime (CanonicalRoundHost h) context (some (steinerForestScheduledJobRouteRowsAnswer [] [] kind later))
          ((steinerUnaryForestOriginalCanonicalRoundClock h).eval context.length) := by
      refine canonicalRoundCompose h graph arrivals tape _ _ live
        (steinerUnaryForestNormalizeRoundMachine_run_short n _ ?_)
      change some (canonicalRoundStatus kind) ≠ some (canonicalRoundStatus .finished)
      cases kind <;> simp_all [canonicalRoundStatus]
    by_cases samplingShort : tape.length < steinerBitBudget graph.toFinset h
    · simp only [ite_eq_left samplingShort]
      simp only [steinerForestOriginalScheduledJobOutcome,ite_eq_left samplingShort] at first
      exact short .sampleShort (by decide) first
    · simp only [ite_eq_right samplingShort]
      cases read : canonicalRoundDecode h graph tape with
      | none =>
        have kind : steinerForestOriginalScheduledJobOutcome h graph arrivals tape job.val job.property = .decodeShort := by
          simp only [steinerForestOriginalScheduledJobOutcome,ite_eq_right samplingShort]
          change (canonicalRoundDecode h graph tape).elim _ _ = _
          rw [read]
          rfl
        rw [kind] at first
        exact short .decodeShort (by decide) first
      | some decoded =>
        exact steinerUnaryForestOriginalCanonicalRoundMachine_run_decoded h graph arrivals tape
          (Nat.le_of_not_gt samplingShort) read

noncomputable def steinerUnaryForestOriginalCanonicalRoundSize (h : ℕ) : Polynomial ℕ :=
  Polynomial.X+Polynomial.C (steinerFinTM2PushBound (CanonicalRoundHost h))*steinerUnaryForestOriginalCanonicalRoundClock h

/-- The exact native result has polynomial length for every finite input tape. -/
theorem steinerForestOriginalCanonicalRoundAnswer_length_le {n : ℕ} (h : ℕ)
    (graph arrivals : List (Fin n × Fin n)) (tape : List Bool) :
    let context := steinerForestOriginalScheduledRoundContext h graph arrivals tape
    (steinerForestOriginalCanonicalRoundAnswer h graph arrivals tape).length ≤
      (steinerUnaryForestOriginalCanonicalRoundSize h).eval context.length := by
  simpa only [steinerUnaryForestOriginalCanonicalRoundSize,Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_mul,Polynomial.eval_C]
    using steinerFinTM2OutputLength_le (CanonicalRoundHost h)
      (steinerUnaryForestOriginalCanonicalRoundMachine_run h graph arrivals tape)

private theorem canonicalRoundJobsNonempty {n : ℕ} (h : ℕ) (G : Arcs (Fin n)) (vertex : Fin n) :
    (steinerForestOriginalRoundingJobs h G).attach ≠ [] := by
  have trials : 0 < earlyTrialCount (Fin n) h := by
    unfold earlyTrialCount
    positivity
  obtain ⟨job,member,_⟩ := exists_steinerForestOriginalRoundingJob h G ⟨0,trials⟩
    ⟨0,Nat.zero_lt_succ _⟩ (heightCopy vertex false heightRoot)
  have present : (⟨job,member⟩ : {job // job ∈ steinerForestOriginalRoundingJobs h G}) ∈
      (steinerForestOriginalRoundingJobs h G).attach := List.mem_attach _ _
  intro empty
  simp [empty] at present

/-- With an original vertex, a short tape produces the sampling-shortage marker. -/
theorem steinerForestOriginalCanonicalRoundAnswer_sampleShort {n : ℕ} (h : ℕ)
    (graph arrivals : List (Fin n × Fin n)) (tape : List Bool) (vertex : Fin n)
    (short : tape.length < steinerBitBudget graph.toFinset h) :
    (steinerForestOriginalCanonicalRoundAnswer h graph arrivals tape).head? =
      some (Sum.inr (Sum.inr (Sum.inl (some .sampleShort)))) := by
  have nonempty := canonicalRoundJobsNonempty h graph.toFinset vertex
  unfold steinerForestOriginalCanonicalRoundAnswer
  cases listed : (steinerForestOriginalRoundingJobs h graph.toFinset).attach with
  | nil => exact (nonempty listed).elim
  | cons job rest =>
    simp only [canonicalRoundAnswerFor,ite_eq_left short]
    rfl

/-- A long enough tape with a failed decode produces the distinct decoding-shortage marker. -/
theorem steinerForestOriginalCanonicalRoundAnswer_decodeShort {n : ℕ} (h : ℕ)
    (graph arrivals : List (Fin n × Fin n)) (tape : List Bool) (vertex : Fin n)
    (enough : steinerBitBudget graph.toFinset h ≤ tape.length)
    (read : decodeCompleteSteinerSeed graph.toFinset h
      (finSteinerEarlyCoordinateIndexWithWordWork graph.toFinset h ((forestScale graph.toFinset h).log2+1) rfl)
      (finSteinerVertexIndex n) (steinerArcIndex graph.toFinset) (tape.take (steinerBitBudget graph.toFinset h)) = none) :
    (steinerForestOriginalCanonicalRoundAnswer h graph arrivals tape).head? =
      some (Sum.inr (Sum.inr (Sum.inl (some .decodeShort)))) := by
  have nonempty := canonicalRoundJobsNonempty h graph.toFinset vertex
  change canonicalRoundDecode h graph tape = none at read
  unfold steinerForestOriginalCanonicalRoundAnswer
  cases listed : (steinerForestOriginalRoundingJobs h graph.toFinset).attach with
  | nil => exact (nonempty listed).elim
  | cons job rest =>
    simp only [canonicalRoundAnswerFor,ite_eq_right (Nat.not_lt.mpr enough),read]
    rfl

end OnlineReachabilityPreservers
