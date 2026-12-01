import OnlineReachabilityPreservers.SteinerUnaryThinCacheSamplesMachine

/-! Open the actual keyed cache, then convert its live records for the thin rounding worker. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev ThinPacketSymbol := SteinerGraphSeedStartSymbol
private abbrev ThinPacketWord := List ThinPacketSymbol
private abbrev ThinPacketPorts := Fin (5+6)
private abbrev ThinPacketFields := steinerUnaryThinCacheFieldsMachine
private abbrev ThinPacketRecords := steinerUnaryThinCacheSamplesMachine
private instance : Fintype ThinPacketSymbol := ThinPacketFields.Γk₀Fin
private instance : Fintype ThinPacketFields.Λ := ThinPacketFields.ΛFin
private instance : Fintype ThinPacketRecords.Λ := ThinPacketRecords.ΛFin
private instance : Fintype ThinPacketFields.σ := ThinPacketFields.σFin
private instance : Fintype ThinPacketRecords.σ := ThinPacketRecords.σFin
private instance : DecidableEq ThinPacketSymbol :=
  inferInstanceAs (DecidableEq (Unit ⊕ (Bool ⊕ (Bool ⊕ Option Bool))))

private inductive ThinPacketControl where
  | gate | finish
  deriving DecidableEq

private instance : Fintype ThinPacketControl where
  elems := {.gate,.finish}
  complete := by intro state; cases state <;> simp

private inductive ThinPacketLabel where
  | fields (state : ThinPacketFields.Λ)
  | records (state : ThinPacketRecords.Λ)
  | control (state : ThinPacketControl)
  deriving Fintype

private abbrev ThinPacketRegister := ThinPacketFields.σ × ThinPacketRecords.σ
private abbrev ThinPacketCode := StackMachineTag.Program ThinPacketPorts ThinPacketSymbol ThinPacketLabel ThinPacketRegister
private def thinPacketInitial : ThinPacketRegister := (ThinPacketFields.initialState,ThinPacketRecords.initialState)
private def thinPacketGate : ThinPacketLabel := .control .gate
private def thinPacketFinish : ThinPacketLabel := .control .finish
private def thinPacketRead : ThinPacketLabel := .records ThinPacketRecords.main

private def thinPacketFieldSlots : Fin 5 ↪ ThinPacketPorts := Fin.castAddEmb 6

private def thinPacketRecordSlots : Fin 7 ↪ ThinPacketPorts where
  toFun slot := ⟨if slot.val=0 then 0 else slot.val+4,by split <;> omega⟩
  inj' := by
    intro i j same
    have values := congrArg Fin.val same
    change (if i.val=0 then 0 else i.val+4)=(if j.val=0 then 0 else j.val+4) at values
    apply Fin.ext
    split_ifs at values <;> omega

private def thinPacketFieldTag : StackMachineTag ThinPacketSymbol ThinPacketSymbol ThinPacketFields.Λ ThinPacketLabel
    ThinPacketFields.σ ThinPacketRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister field := (field,ThinPacketRecords.initialState)
  readRegister := Prod.fst
  writeLabel := .fields
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def thinPacketRecordTag : StackMachineTag ThinPacketSymbol ThinPacketSymbol ThinPacketRecords.Λ ThinPacketLabel
    ThinPacketRecords.σ ThinPacketRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister record := (ThinPacketFields.initialState,record)
  readRegister := Prod.snd
  writeLabel := .records
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def thinPacketProgram : ThinPacketLabel → ThinPacketCode
  | .fields label => StackIndexEmbedding.statement thinPacketFieldSlots
    (thinPacketFieldTag.returningStatement thinPacketGate (ThinPacketFields.m label))
  | .records label => StackIndexEmbedding.statement thinPacketRecordSlots
    (thinPacketRecordTag.returningStatement thinPacketFinish (ThinPacketRecords.m label))
  | .control .gate => peek 4 (fun _ tag => (tag,ThinPacketRecords.initialState)) <|
      branch (fun register => decide (register.1=some (steinerLateSeedStatusTag .ready)))
        (load (fun _ => thinPacketInitial) (goto fun _ => thinPacketRead)) (load (fun _ => thinPacketInitial) halt)
  | .control .finish => load (fun _ => thinPacketInitial) halt

/-- The second worker reads the same live tape and preserves the decoded header archives. -/
abbrev steinerUnaryThinCachePacketMachine : FinTM2 where
  K := ThinPacketPorts
  k₀ := 0
  k₁ := 9
  Γ _ := ThinPacketSymbol
  Λ := ThinPacketLabel
  σ := ThinPacketRegister
  main := .fields ThinPacketFields.main
  initialState := thinPacketInitial
  m := thinPacketProgram

private abbrev ThinPacketHost := steinerUnaryThinCachePacketMachine
private abbrev ThinPacketLow := Fin 5 → ThinPacketWord
private abbrev ThinPacketHigh := Fin 6 → ThinPacketWord
private def thinPacketCfg (label : Option ThinPacketLabel) (low : ThinPacketLow) (high : ThinPacketHigh) : ThinPacketHost.Cfg :=
  ⟨label,thinPacketInitial,Fin.addCases low high⟩
private abbrev ThinPacketRun (first last : ThinPacketHost.Cfg) (ticks : ℕ) :=
  EvalsToInTime ThinPacketHost.step first (some last) ticks

private def thinPacketThen {first middle last : ThinPacketHost.Cfg} {x y : ℕ}
    (before : ThinPacketRun first middle x) (after : ThinPacketRun middle last y) : ThinPacketRun first last (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ before after

private def thinPacketLow (status : SteinerLateSeedStatus) (live graph early hubs : ThinPacketWord) : ThinPacketLow :=
  ![live,graph,early,hubs,[steinerLateSeedStatusTag status]]
private def thinPacketHigh (samples keys : ThinPacketWord) : ThinPacketHigh := ![[],[],[],[],samples,keys]

/-- Feed the actual initializer's cache reply into the same header tape. -/
def steinerUnaryThinCachePacketStart (word : ThinPacketWord) : ThinPacketHost.Cfg :=
  thinPacketCfg (some ThinPacketHost.main) ![word,[],[],[],[]] (fun _ => [])

/-- Keep the status, graph, seed archives, unread suffix, and both converted streams. -/
def steinerUnaryThinCachePacketHalted (status : SteinerLateSeedStatus) (live graph early hubs samples keys : ThinPacketWord) :
    ThinPacketHost.Cfg := thinPacketCfg none (thinPacketLow status live graph early hubs) (thinPacketHigh samples keys)

private theorem thinPacketFieldsTapes (tapes : ThinPacketLow) :
    StackIndexEmbedding.tapesAt thinPacketFieldSlots tapes (fun _ => []) = Fin.addCases tapes (fun _ => [] : ThinPacketHigh) := by
  funext slot
  refine Fin.addCases ?_ ?_ slot
  · intro i
    rw [Fin.addCases_left]
    change StackIndexEmbedding.tapesAt thinPacketFieldSlots tapes (fun _ => []) (thinPacketFieldSlots i)=tapes i
    rw [StackIndexEmbedding.tapesAt_image]
  · intro i
    rw [Fin.addCases_right,StackIndexEmbedding.tapesAt_extra]
    intro j same
    have values := congrArg Fin.val same
    change j.val=5+i.val at values
    omega

private theorem thinPacketRecordsLow {i : Fin 5} (nonzero : i≠0) (j : Fin 7) :
    thinPacketRecordSlots j≠Fin.castAdd 6 i := by
  intro same
  have value := congrArg Fin.val same
  have inside : i.val≠0 := fun h => nonzero (Fin.ext h)
  change (if j.val=0 then 0 else j.val+4)=i.val at value
  split_ifs at value <;> omega

private theorem thinPacketRecordsTapes (low : ThinPacketLow) (child : Fin 7 → ThinPacketWord) :
    StackIndexEmbedding.tapesAt thinPacketRecordSlots child (Fin.addCases low (fun _ => [] : ThinPacketHigh)) =
      Fin.addCases (Function.update low 0 (child 0)) (fun i : Fin 6 => child i.succ) := by
  funext slot
  refine Fin.addCases ?_ ?_ slot
  · intro i
    rw [Fin.addCases_left]
    by_cases zero : i=0
    · subst i
      have start : thinPacketRecordSlots (0 : Fin 7)=Fin.castAdd 6 (0 : Fin 5) := rfl
      rw [← start,StackIndexEmbedding.tapesAt_image,Function.update_self]
    · rw [StackIndexEmbedding.tapesAt_extra _ _ _ (thinPacketRecordsLow zero),Fin.addCases_left,Function.update_of_ne zero]
  · intro i
    rw [Fin.addCases_right]
    have offset : thinPacketRecordSlots i.succ = Fin.natAdd 5 i := by
      apply Fin.ext
      change (if i.succ.val=0 then 0 else i.succ.val+4)=5+i.val
      simp only [Fin.val_succ,Nat.succ_ne_zero,ite_false]
      omega
    rw [← offset,StackIndexEmbedding.tapesAt_image]

private noncomputable def thinPacketFieldsMounted (cfg : ThinPacketFields.Cfg) : ThinPacketHost.Cfg :=
  StackIndexEmbedding.mountedReturn thinPacketFieldSlots thinPacketFieldTag thinPacketGate (fun _ => []) cfg

private theorem thinPacketFieldsMountedTapes (cfg : ThinPacketFields.Cfg) :
    (thinPacketFieldsMounted cfg).stk = Fin.addCases cfg.stk (fun _ => [] : ThinPacketHigh) := by
  change StackIndexEmbedding.tapesAt thinPacketFieldSlots (fun p => (cfg.stk p).map id) (fun _ => []) = _
  simpa only [List.map_id] using thinPacketFieldsTapes cfg.stk

private noncomputable def thinPacketFieldsRun {input live graph early hubs : ThinPacketWord} {status : SteinerLateSeedStatus}
    {ticks : ℕ} (run : EvalsToInTime ThinPacketFields.step (steinerUnaryThinCacheFieldsStart input)
      (some (steinerUnaryThinCacheFieldsHalted status graph early hubs live)) ticks) :
    ThinPacketRun (steinerUnaryThinCachePacketStart input)
      (thinPacketCfg (some thinPacketGate) (thinPacketLow status live graph early hubs) (fun _ => [])) ticks := by
  have carried := StackIndexEmbedding.mountedReturn_run thinPacketFieldSlots thinPacketFieldTag thinPacketGate (fun _ => [])
    (host := thinPacketProgram) (fun _ => rfl) run
  change ThinPacketRun (thinPacketFieldsMounted (steinerUnaryThinCacheFieldsStart input))
    (thinPacketFieldsMounted (steinerUnaryThinCacheFieldsHalted status graph early hubs live)) ticks at carried
  have started : thinPacketFieldsMounted (steinerUnaryThinCacheFieldsStart input) = steinerUnaryThinCachePacketStart input := by
    have chart := thinPacketFieldsMountedTapes (steinerUnaryThinCacheFieldsStart input)
    rw [steinerUnaryThinCacheFieldsStart_stk] at chart
    exact congrArg (fun tapes : ThinPacketPorts → ThinPacketWord => (⟨some ThinPacketHost.main,thinPacketInitial,tapes⟩ : ThinPacketHost.Cfg)) chart
  have scanned : thinPacketFieldsMounted (steinerUnaryThinCacheFieldsHalted status graph early hubs live) =
      thinPacketCfg (some thinPacketGate) (thinPacketLow status live graph early hubs) (fun _ => []) := by
    have chart := thinPacketFieldsMountedTapes (steinerUnaryThinCacheFieldsHalted status graph early hubs live)
    rw [steinerUnaryThinCacheFieldsHalted_stk] at chart
    exact congrArg (fun tapes : ThinPacketPorts → ThinPacketWord => (⟨some thinPacketGate,thinPacketInitial,tapes⟩ : ThinPacketHost.Cfg)) chart
  rwa [started,scanned] at carried

private noncomputable def thinPacketRecordsMounted (low : ThinPacketLow) (cfg : ThinPacketRecords.Cfg) : ThinPacketHost.Cfg :=
  StackIndexEmbedding.mountedReturn thinPacketRecordSlots thinPacketRecordTag thinPacketFinish (Fin.addCases low (fun _ => [] : ThinPacketHigh)) cfg

private theorem thinPacketRecordsMountedTapes (low : ThinPacketLow) (cfg : ThinPacketRecords.Cfg) :
    (thinPacketRecordsMounted low cfg).stk = Fin.addCases (Function.update low 0 (cfg.stk 0)) (fun i : Fin 6 => cfg.stk i.succ) := by
  change StackIndexEmbedding.tapesAt thinPacketRecordSlots (fun p => (cfg.stk p).map id) (Fin.addCases low (fun _ => [] : ThinPacketHigh)) = _
  simpa only [List.map_id] using thinPacketRecordsTapes low cfg.stk

private theorem thinPacketLowReplace (status : SteinerLateSeedStatus) (old new graph early hubs : ThinPacketWord) :
    Function.update (thinPacketLow status old graph early hubs) 0 new=thinPacketLow status new graph early hubs := by
  funext i; fin_cases i <;> rfl

private noncomputable def thinPacketRecordsRun {m : ℕ} (rows : SteinerArcSeedPairRequest m) (suffix graph early hubs : ThinPacketWord) :
    let paired := encodeSteinerUnaryArcSeedPairedRows rows
    let live := paired++steinerSeedIndexFieldEnd true::suffix
    let samples := (steinerUnaryThinCacheSamplesAnswer rows).reverse
    let keys := (steinerUnaryThinCacheSamplesKeys rows).reverse
    ThinPacketRun (thinPacketCfg (some thinPacketRead) (thinPacketLow .ready live graph early hubs) (fun _ => []))
      (thinPacketCfg (some thinPacketFinish) (thinPacketLow .ready suffix graph early hubs) (thinPacketHigh samples keys))
      (6*paired.length+1) := by
  intro paired live samples keys
  let low := thinPacketLow .ready [] graph early hubs
  have core := steinerUnaryThinCacheSamplesMachine_run rows suffix
  have carried := StackIndexEmbedding.mountedReturn_run thinPacketRecordSlots thinPacketRecordTag thinPacketFinish
    (Fin.addCases low (fun _ => [] : ThinPacketHigh)) (host := thinPacketProgram) (fun _ => rfl) core
  change ThinPacketRun (thinPacketRecordsMounted low (steinerUnaryThinCacheSamplesStart live))
    (thinPacketRecordsMounted low (steinerUnaryThinCacheSamplesHalted suffix samples keys)) (6*paired.length+1) at carried
  have started : thinPacketRecordsMounted low (steinerUnaryThinCacheSamplesStart live) =
      thinPacketCfg (some thinPacketRead) (thinPacketLow .ready live graph early hubs) (fun _ => []) := by
    have chart := thinPacketRecordsMountedTapes low (steinerUnaryThinCacheSamplesStart live)
    rw [steinerUnaryThinCacheSamplesStart_stk] at chart
    have high : (fun i : Fin 6 => (![live,[],[],[],[],[],[]] : Fin 7 → ThinPacketWord) i.succ)=(fun _ => []) := by
      funext i
      fin_cases i <;> rfl
    change (thinPacketRecordsMounted low (steinerUnaryThinCacheSamplesStart live)).stk =
      Fin.addCases (Function.update (thinPacketLow .ready [] graph early hubs) 0 live)
        (fun i : Fin 6 => (![live,[],[],[],[],[],[]] : Fin 7 → ThinPacketWord) i.succ) at chart
    rw [thinPacketLowReplace,high] at chart
    exact congrArg (fun tapes : ThinPacketPorts → ThinPacketWord => (⟨some thinPacketRead,thinPacketInitial,tapes⟩ : ThinPacketHost.Cfg)) chart
  have ended : thinPacketRecordsMounted low (steinerUnaryThinCacheSamplesHalted suffix samples keys) =
      thinPacketCfg (some thinPacketFinish) (thinPacketLow .ready suffix graph early hubs) (thinPacketHigh samples keys) := by
    have chart := thinPacketRecordsMountedTapes low (steinerUnaryThinCacheSamplesHalted suffix samples keys)
    rw [steinerUnaryThinCacheSamplesHalted_stk] at chart
    have high : (fun i : Fin 6 => (![suffix,[],[],[],[],samples,keys] : Fin 7 → ThinPacketWord) i.succ)=thinPacketHigh samples keys := by
      funext i
      fin_cases i <;> rfl
    change (thinPacketRecordsMounted low (steinerUnaryThinCacheSamplesHalted suffix samples keys)).stk =
      Fin.addCases (Function.update (thinPacketLow .ready [] graph early hubs) 0 suffix)
        (fun i : Fin 6 => (![suffix,[],[],[],[],samples,keys] : Fin 7 → ThinPacketWord) i.succ) at chart
    rw [thinPacketLowReplace,high] at chart
    exact congrArg (fun tapes : ThinPacketPorts → ThinPacketWord => (⟨some thinPacketFinish,thinPacketInitial,tapes⟩ : ThinPacketHost.Cfg)) chart
  rwa [started,ended] at carried

/-- Successful decoding produces the exact rounding samples and canonical keys while keeping the original header. -/
noncomputable def steinerUnaryThinCachePacketMachine_ready {n w v : ℕ} (graph : List (Fin n × Fin n))
    (early : List (Fin (2^w))) (hubs : List (Fin v × ℕ)) (records : Fin graph.toFinset.card → Fin graph.toFinset.card × ℕ)
    (suffix : ThinPacketWord) :
    let input := encodeSteinerUnarySeedCacheAnswer graph early hubs records suffix
    let rows := steinerUnaryCanonicalArcSeedPairRequest graph.toFinset records
    ThinPacketRun (steinerUnaryThinCachePacketStart input)
      (steinerUnaryThinCachePacketHalted .ready suffix (steinerUnaryThinCacheGraph graph).reverse
        (encodeSteinerGraphSeedEarlyValues early).reverse (encodeSteinerSeedIndexUnaryField hubs).reverse
        (steinerUnaryThinCacheSamplesAnswer rows).reverse (steinerUnaryThinCacheSamplesKeys rows).reverse)
      (7*input.length+3) := by
  intro input rows
  let R := encodeSteinerUnaryArcSeedPairedRows rows
  let tail := R++steinerSeedIndexFieldEnd true::suffix
  let G := (steinerUnaryThinCacheGraph graph).reverse
  let E := (encodeSteinerGraphSeedEarlyValues early).reverse
  let H := (encodeSteinerSeedIndexUnaryField hubs).reverse
  let low := thinPacketLow .ready tail G E H
  have initial := thinPacketFieldsRun (steinerUnaryThinCacheFieldsMachine_ready graph early hubs records suffix)
  have gate : ThinPacketRun (thinPacketCfg (some thinPacketGate) low (fun _ => []))
      (thinPacketCfg (some thinPacketRead) low (fun _ => [])) 1 := ⟨⟨1,rfl⟩,le_rfl⟩
  have recordsRun := thinPacketRecordsRun rows suffix G E H
  have done : ThinPacketRun (thinPacketCfg (some thinPacketFinish) (thinPacketLow .ready suffix G E H)
      (thinPacketHigh (steinerUnaryThinCacheSamplesAnswer rows).reverse (steinerUnaryThinCacheSamplesKeys rows).reverse))
      (steinerUnaryThinCachePacketHalted .ready suffix G E H (steinerUnaryThinCacheSamplesAnswer rows).reverse
        (steinerUnaryThinCacheSamplesKeys rows).reverse) 1 := ⟨⟨1,rfl⟩,le_rfl⟩
  have all := thinPacketThen (thinPacketThen (thinPacketThen initial gate) recordsRun) done
  have fits : R.length ≤ input.length := by
    change R.length ≤ (steinerUnaryThinCacheGraph graph++steinerGraphSeedEarlyDivider::
      ((encodeSteinerGraphSeedEarlyValues early++steinerGraphSeedEarlyDivider::encodeSteinerSeedIndexUnaryField hubs)++
        steinerSeedIndexFieldEnd false::tail)).length
    simp only [tail,List.length_cons,List.length_append]
    omega
  refine ⟨all.toEvalsTo,all.steps_le_m.trans ?_⟩
  change input.length+1+(6*R.length+1)+1≤_
  omega

/-- Keep the graph, canonical keys and failure status, including the exact unread external tape if present. -/
noncomputable def steinerUnaryThinCachePacketMachine_failed {n : ℕ} (graph : List (Fin n × Fin n)) (external : Option (List Bool)) :
    let seed := external.elim [] fun bits => Sum.inl ()::bits.map (steinerGraphSeedWordSymbol ∘ some)
    let status := external.elim .sampleShort fun _ => .decoderShort
    let input := encodeSteinerUnarySeedCacheFrame graph seed
    ThinPacketRun (steinerUnaryThinCachePacketStart input)
      (steinerUnaryThinCachePacketHalted status seed (steinerUnaryThinCacheGraph graph).reverse (steinerUnaryThinCacheKeys graph).reverse [] [] [])
      (input.length+2) := by
  intro seed status input
  let low := thinPacketLow status seed (steinerUnaryThinCacheGraph graph).reverse (steinerUnaryThinCacheKeys graph).reverse []
  have initial := thinPacketFieldsRun (steinerUnaryThinCacheFieldsMachine_failed graph external)
  have gate : ThinPacketRun (thinPacketCfg (some thinPacketGate) low (fun _ => []))
      (steinerUnaryThinCachePacketHalted status seed (steinerUnaryThinCacheGraph graph).reverse (steinerUnaryThinCacheKeys graph).reverse [] [] []) 1 := by
    have blank : thinPacketHigh [] [] = (fun _ => []) := by
      funext i
      fin_cases i <;> rfl
    unfold steinerUnaryThinCachePacketHalted
    rw [blank]
    cases external <;> exact ⟨⟨1,rfl⟩,le_rfl⟩
  have run := thinPacketThen initial gate
  change ThinPacketRun (steinerUnaryThinCachePacketStart input) _ (input.length+1+1) at run
  simpa only [Nat.add_assoc] using run

theorem steinerUnaryThinCachePacketStart_stk (word : ThinPacketWord) :
    (steinerUnaryThinCachePacketStart word).stk = fun i => if i=0 then word else [] := by
  funext i
  fin_cases i <;> rfl

end OnlineReachabilityPreservers
