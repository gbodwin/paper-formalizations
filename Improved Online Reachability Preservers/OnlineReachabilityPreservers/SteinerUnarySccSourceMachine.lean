import OnlineReachabilityPreservers.SteinerUnarySccPreserverMachine

/-! Transpose before choosing paths and crossing representatives for the source-restricted algorithm. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev SccSourceArc (n : ℕ) := Fin n × Fin n
private abbrev SccSourceSymbol := SteinerGraphSeedStartSymbol
private abbrev SccSourceWord := List SccSourceSymbol
private abbrev SccSourceReverse := steinerUnaryReverseGraphMachine
private abbrev SccSourceSwap := steinerUnarySccSwapRowsMachine
private abbrev SccSourceSink := steinerUnarySccPreserverMachine
private def sccSourceDivider : SccSourceSymbol := steinerGraphSeedEarlyDivider

/-- Choose crossing representatives in the transpose, then return their original directions. -/
noncomputable def steinerUnarySccSourceRows {n : ℕ} (graph demands : List (SccSourceArc n)) : List (SccSourceArc n) :=
  (steinerUnarySccPreserverRows false (graph.map Prod.swap) (demands.map Prod.swap)).map Prod.swap

/-- This transposed tie convention is the exact `sourcePreserver` used in the Section 5 replay. -/
theorem steinerUnarySccSourceRows_toFinset {n : ℕ} (graph demands : List (SccSourceArc n)) :
    (steinerUnarySccSourceRows graph demands).toFinset=sourcePreserver graph.toFinset demands := by
  rw [steinerUnarySccSourceRows,reverseArcList_toFinset,steinerUnarySccPreserverRows_toFinset,reverseArcList_toFinset]
  rfl

private instance : DecidableEq SccSourceSymbol :=
  inferInstanceAs (DecidableEq (Unit ⊕ (Bool ⊕ (Bool ⊕ Option Bool))))
private instance : Fintype SccSourceSymbol := SccSourceSink.Γk₀Fin
private instance : Fintype SccSourceReverse.Λ := SccSourceReverse.ΛFin
private instance : Fintype SccSourceReverse.σ := SccSourceReverse.σFin
private instance : Fintype SccSourceSwap.Λ := SccSourceSwap.ΛFin
private instance : Fintype SccSourceSwap.σ := SccSourceSwap.σFin
private instance : Fintype SccSourceSink.Λ := SccSourceSink.ΛFin
private instance : Fintype SccSourceSink.σ := SccSourceSink.σFin

private inductive SccSourceLabel where
  | graph (restore : Bool) (step : SccSourceReverse.Λ)
  | rows (result : Bool) (step : SccSourceSwap.Λ)
  | copy | restore | mark | frame
  | sink (step : SccSourceSink.Λ)
  | finish
  deriving Fintype

private abbrev SccSourceRegister := Option SccSourceSymbol × SccSourceReverse.σ × SccSourceSwap.σ × SccSourceSink.σ
private abbrev SccSourceCode := StackMachineTag.Program (Fin 178) SccSourceSymbol SccSourceLabel SccSourceRegister
private def sccSourceInitial : SccSourceRegister := (none,SccSourceReverse.initialState,SccSourceSwap.initialState,SccSourceSink.initialState)
private def sccSourceRecord (seen : Option SccSourceSymbol) : SccSourceRegister := (seen,sccSourceInitial.2)
private def sccSourceSinkEntry : SccSourceSink.Λ := (steinerUnarySccPreserverStart false [] []).l.getD SccSourceSink.main

private def sccSourceSmallPorts (first : Fin 178) (p : Fin 3) : Fin 178 := ![first,176,177] p
private def sccSourceSmallSlots (first : Fin 178) (below : first.val<176) : Fin 3 ↪ Fin 178 where
  toFun := sccSourceSmallPorts first
  inj' := by
    intro a b same
    fin_cases a <;> fin_cases b <;> first | rfl | exact False.elim (by
      have values := congrArg Fin.val same
      change _ at values
      simp [sccSourceSmallPorts] at values <;> omega)

private def sccSourceGraphSlots := sccSourceSmallSlots 173 (by decide)
private def sccSourceRowsPort (result : Bool) : Fin 173 := if result then 70 else 63
private def sccSourceSinkSlots : Fin 173 ↪ Fin 178 where
  toFun p := ⟨p.val,p.isLt.trans (by decide)⟩
  inj' := fun _ _ same => Fin.ext (congrArg (Fin.val : Fin 178 → ℕ) same)
private def sccSourceRowsSlots (result : Bool) := sccSourceSmallSlots (sccSourceSinkSlots (sccSourceRowsPort result))
  (by cases result <;> decide)

private def sccSourceGraphAfter (restore : Bool) : SccSourceLabel := .rows restore SccSourceSwap.main
private def sccSourceRowsAfter (result : Bool) : SccSourceLabel := if result then .finish else .copy

private def sccSourceGraphTag (restore : Bool) : StackMachineTag SteinerUnaryCappedRowsSymbol SccSourceSymbol
    SccSourceReverse.Λ SccSourceLabel SccSourceReverse.σ SccSourceRegister where
  writeSymbol := fun token => Sum.inr (Sum.inr token)
  readSymbol
    | .inr (.inr token) => some token
    | _ => none
  writeRegister s := (none,s,SccSourceSwap.initialState,SccSourceSink.initialState)
  readRegister := fun s => s.2.1
  writeLabel := .graph restore
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def sccSourceRowsTag (result : Bool) : StackMachineTag SccSourceSymbol SccSourceSymbol
    SccSourceSwap.Λ SccSourceLabel SccSourceSwap.σ SccSourceRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister s := (none,SccSourceReverse.initialState,s,SccSourceSink.initialState)
  readRegister := fun s => s.2.2.1
  writeLabel := .rows result
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def sccSourceSinkTag : StackMachineTag SccSourceSymbol SccSourceSymbol
    SccSourceSink.Λ SccSourceLabel SccSourceSink.σ SccSourceRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister s := (none,SccSourceReverse.initialState,SccSourceSwap.initialState,s)
  readRegister := fun s => s.2.2.2
  writeLabel := .sink
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def sccSourceCopy : StackWordCopy (Fin 178) SccSourceSymbol SccSourceLabel SccSourceRegister where
  source := 173
  scratch := 175
  destination := 174
  source_scratch := by decide
  source_destination := by decide
  scratch_destination := by decide
  scan := .copy
  restore := .restore
  after := some .mark
  initial := sccSourceInitial
  record := sccSourceRecord
  read := Prod.fst
  read_record _ := rfl

private def sccSourceFrame : StackPrefixMove (Fin 178) SccSourceSymbol SccSourceLabel SccSourceRegister where
  source := 174
  destination := 52
  apart := by decide
  delimiter := none
  insert := []
  again := .frame
  after := some (.sink sccSourceSinkEntry)
  initial := sccSourceInitial
  record := sccSourceRecord
  read := Prod.fst
  read_record _ := rfl

private def sccSourceProgram : SccSourceLabel → SccSourceCode
  | .graph restore state => StackIndexEmbedding.statement sccSourceGraphSlots <|
      (sccSourceGraphTag restore).returningStatement (sccSourceGraphAfter restore) (SccSourceReverse.m state)
  | .rows result state => StackIndexEmbedding.statement (sccSourceRowsSlots result) <|
      (sccSourceRowsTag result).returningStatement (sccSourceRowsAfter result) (SccSourceSwap.m state)
  | .copy => sccSourceCopy.scanCode
  | .restore => sccSourceCopy.restorePart.code
  | .mark => push 52 (fun _ => sccSourceDivider) (goto fun _ => .frame)
  | .frame => sccSourceFrame.code
  | .sink state => StackIndexEmbedding.statement sccSourceSinkSlots <|
      sccSourceSinkTag.returningStatement (.graph true SccSourceReverse.main) (SccSourceSink.m state)
  | .finish => halt

/-- Run the forward SCC preserver on the native transpose and restore the original arc directions. -/
abbrev steinerUnarySccSourceMachine : FinTM2 where
  K := Fin 178
  k₀ := 173
  k₁ := 70
  Γ _ := SccSourceSymbol
  Λ := SccSourceLabel
  σ := SccSourceRegister
  main := .graph false SccSourceReverse.main
  initialState := sccSourceInitial
  m := sccSourceProgram

private abbrev SccSourceHost := steinerUnarySccSourceMachine
private abbrev SccSourceTapes := Fin 178 → SccSourceWord
private abbrev SccSourceLower := Fin 173 → SccSourceWord
private structure SccSourceFields where
  raw : SccSourceWord := []
  reversed : SccSourceWord := []
  lower : SccSourceLower := fun _ => []

private def sccSourceTapes (f : SccSourceFields) : SccSourceTapes := fun port =>
  if port=173 then f.raw else if port=174 then f.reversed else if low : port.val<173 then f.lower ⟨port.val,low⟩ else []
private def sccSourceCfg (label : Option SccSourceLabel) (f : SccSourceFields) : SccSourceHost.Cfg :=
  ⟨label,sccSourceInitial,sccSourceTapes f⟩
private abbrev SccSourceRun (first last : SccSourceHost.Cfg) (ticks : ℕ) :=
  EvalsToInTime SccSourceHost.step first (some last) ticks

private def sccSourceLowerInput (queue suffix : SccSourceWord) : SccSourceLower := fun p =>
  if p=52 then suffix else if p=63 then queue else []

/-- The original graph and bare chronological requests arrive on separate tapes. -/
def steinerUnarySccSourceStart (raw queue suffix : SccSourceWord) : SccSourceHost.Cfg :=
  sccSourceCfg (some SccSourceHost.main) {raw,lower := sccSourceLowerInput queue suffix}

/-- Retain the original graph and the transposed run's archives with the final output in original directions. -/
def steinerUnarySccSourceHalted (raw : SccSourceWord) (sinkTapes : SccSourceLower) (output : SccSourceWord) : SccSourceHost.Cfg :=
  sccSourceCfg none {raw,lower := Function.update sinkTapes 70 output}

private def sccSourceOne {first last : SccSourceHost.Cfg} (step : SccSourceHost.step first=some last) :
    SccSourceRun first last 1 := ⟨⟨1,step⟩,le_rfl⟩
private def sccSourceThen {first middle last : SccSourceHost.Cfg} {x y : ℕ}
    (before : SccSourceRun first middle x) (after : SccSourceRun middle last y) :
    SccSourceRun first last (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ before after

private theorem sccSourceSetRaw (f : SccSourceFields) (word : SccSourceWord) :
    Function.update (sccSourceTapes f) 173 word=sccSourceTapes {f with raw := word} := by
  funext p
  by_cases same : p=173
  · subst p
    rfl
  · simp [sccSourceTapes,same]

/-- Replace only the source worker's full graph word. -/
theorem steinerUnarySccSourceStart_set_raw (raw queue suffix word : SccSourceWord) :
    Function.update (steinerUnarySccSourceStart raw queue suffix).stk 173 word=
      (steinerUnarySccSourceStart word queue suffix).stk :=
  sccSourceSetRaw {raw,lower := sccSourceLowerInput queue suffix} word

/-- Keep a running stack bank in order while writing to one of its low ports. -/
theorem StackIndexEmbedding.update_addCases_left {m n : ℕ} {A : Type}
    (left : Fin m → A) (right : Fin n → A) (port : Fin m) (value : A) :
    Function.update (Fin.addCases (motive := fun _ => A) left right) (Fin.castAdd n port) value=
      Fin.addCases (motive := fun _ => A) (Function.update left port value) right := by
  funext target
  refine Fin.addCases (motive := fun i => Function.update (Fin.addCases (motive := fun _ => A) left right) (Fin.castAdd n port) value i=
    Fin.addCases (motive := fun _ => A) (Function.update left port value) right i) ?_ ?_ target
  · intro i
    by_cases same : i=port
    · subst i
      simp only [Function.update_self,Fin.addCases_left]
    · have apart : Fin.castAdd n i≠Fin.castAdd n port := fun equal =>
        same (Fin.ext (congrArg (Fin.val : Fin (m+n) → ℕ) equal))
      simp only [Function.update_of_ne apart,Fin.addCases_left,Function.update_of_ne same]
  · intro i
    have apart : Fin.natAdd m i≠Fin.castAdd n port := by
      intro same
      have values : m+i.val=port.val := congrArg Fin.val same
      omega
    simp only [Function.update_of_ne apart,Fin.addCases_right]

private theorem sccSourceSetReversed (f : SccSourceFields) (word : SccSourceWord) :
    Function.update (sccSourceTapes f) 174 word=sccSourceTapes {f with reversed := word} := by
  funext p
  by_cases same : p=174
  · subst p
    rfl
  · simp [sccSourceTapes,same]

private theorem sccSourceTapesLower (f : SccSourceFields) (i : Fin 173) :
    sccSourceTapes f (sccSourceSinkSlots i)=f.lower i := by
  have hi : (sccSourceSinkSlots i).val<173 := i.isLt
  have notRaw : sccSourceSinkSlots i≠173 := by
    intro same
    have val := congrArg Fin.val same
    change i.val=173 at val
    omega
  have notReversed : sccSourceSinkSlots i≠174 := by
    intro same
    have val := congrArg Fin.val same
    change i.val=174 at val
    omega
  simp only [sccSourceTapes,notRaw,notReversed,ite_false,dite_eq_left hi]
  rfl

private theorem sccSourceSetLower (f : SccSourceFields) (port : Fin 173) (word : SccSourceWord) :
    Function.update (sccSourceTapes f) (sccSourceSinkSlots port) word=
      sccSourceTapes {f with lower := Function.update f.lower port word} := by
  funext p
  by_cases low : p.val<173
  · let i : Fin 173 := ⟨p.val,low⟩
    have same : sccSourceSinkSlots i=p := Fin.ext rfl
    rw [←same]
    by_cases hi : i=port
    · simp only [hi,Function.update_self,sccSourceTapesLower]
    · have apart : sccSourceSinkSlots i≠sccSourceSinkSlots port := fun same => hi (sccSourceSinkSlots.injective same)
      simp only [Function.update_of_ne apart,sccSourceTapesLower,Function.update_of_ne hi]
  · have apart : p≠sccSourceSinkSlots port := by
      intro same
      apply low
      rw [same]
      exact port.isLt
    simp only [Function.update_of_ne apart,sccSourceTapes,dite_eq_right low]

private noncomputable def sccSourceFlipGraph {n : ℕ} (graph : List (SccSourceArc n)) (f : SccSourceFields) (restore : Bool) :
    let raw := steinerUnarySccConnectorGraphWord graph
    let flipped := steinerUnarySccConnectorGraphWord (graph.map Prod.swap)
    SccSourceRun (sccSourceCfg (some (.graph restore SccSourceReverse.main)) {f with raw})
      (sccSourceCfg (some (sccSourceGraphAfter restore)) {f with raw := flipped}) (3*raw.length+2) := by
  intro raw flipped
  let request : SteinerUnaryGraphQueryFrame := (n,graph.map steinerUnaryArcValues)
  let input := encodeSteinerUnaryReverseGraph request
  let answer := steinerUnaryReverseGraphAnswer request
  let next := sccSourceGraphAfter restore
  let tag := sccSourceGraphTag restore
  let extra := sccSourceTapes {f with raw := []}
  have entered := StackIndexEmbedding.mountedReturn_mappedSingleton sccSourceGraphSlots tag next extra
    (fun i => by fin_cases i <;> rfl) (initList SccSourceReverse input) SccSourceReverse.k₀ input
    (.graph restore SccSourceReverse.main) sccSourceInitial rfl rfl (fun _ => rfl)
  have returned := StackIndexEmbedding.mountedReturn_mappedSingleton sccSourceGraphSlots tag next extra
    (fun i => by fin_cases i <;> rfl) (haltList SccSourceReverse answer) SccSourceReverse.k₁ answer
    next sccSourceInitial rfl rfl (fun _ => rfl)
  have child := StackIndexEmbedding.mountedReturn_run sccSourceGraphSlots tag next extra
    (base := SccSourceReverse.m) (host := sccSourceProgram) (fun _ => rfl) (steinerUnaryReverseGraphMachine_run request)
  rw [entered,returned] at child
  have shape : input.map tag.writeSymbol=raw := rfl
  have answerShape : answer.map tag.writeSymbol=flipped := by
    rw [show answer=encodeSteinerUnaryGraphHopCodes (graph.map Prod.swap) from steinerUnaryReverseGraphAnswer_fin graph]
    rfl
  have size : input.length=raw.length := by rw [←shape,List.length_map]
  change SccSourceRun ⟨some (.graph restore SccSourceReverse.main),sccSourceInitial,
    Function.update extra 173 (input.map tag.writeSymbol)⟩
    ⟨some next,sccSourceInitial,Function.update extra 173 (answer.map tag.writeSymbol)⟩ (3*input.length+2) at child
  rw [shape,answerShape,size] at child
  simpa only [extra,sccSourceSetRaw,sccSourceCfg] using child

private noncomputable def sccSourceFlipRows {n : ℕ} (rows : List (SccSourceArc n)) (f : SccSourceFields) (result : Bool) :
    let slot := sccSourceRowsPort result
    let pairs := encodeSteinerUnaryCutRowStream rows
    let flipped := encodeSteinerUnaryCutRowStream (rows.map Prod.swap)
    SccSourceRun (sccSourceCfg (some (.rows result SccSourceSwap.main)) {f with lower := Function.update f.lower slot pairs})
      (sccSourceCfg (some (sccSourceRowsAfter result)) {f with lower := Function.update f.lower slot flipped})
      (steinerUnarySccSwapRowsClock.eval pairs.length) := by
  intro slot pairs flipped
  let next := sccSourceRowsAfter result
  let tag := sccSourceRowsTag result
  let extra := sccSourceTapes {f with lower := Function.update f.lower slot []}
  have empty (i : Fin 3) : extra (sccSourceRowsSlots result i)=[] := by
    fin_cases i
    · change sccSourceTapes {f with lower := Function.update f.lower slot []} (sccSourceSinkSlots slot)=[]
      simp only [sccSourceTapesLower,Function.update_self]
    · cases result <;> rfl
    · cases result <;> rfl
  have entered := StackIndexEmbedding.mountedReturn_mappedSingleton (sccSourceRowsSlots result) tag next extra
    empty (initList SccSourceSwap pairs) SccSourceSwap.k₀ pairs (.rows result SccSourceSwap.main)
    sccSourceInitial rfl rfl (fun _ => rfl)
  have returned := StackIndexEmbedding.mountedReturn_mappedSingleton (sccSourceRowsSlots result) tag next extra
    empty (haltList SccSourceSwap flipped) SccSourceSwap.k₁ flipped next sccSourceInitial rfl rfl (fun _ => rfl)
  have child := StackIndexEmbedding.mountedReturn_run (sccSourceRowsSlots result) tag next extra
    (base := SccSourceSwap.m) (host := sccSourceProgram) (fun _ => rfl) (steinerUnarySccSwapRowsMachine_run rows)
  rw [entered,returned] at child
  change SccSourceRun ⟨some (.rows result SccSourceSwap.main),sccSourceInitial,
    Function.update extra (sccSourceSinkSlots slot) (pairs.map id)⟩
    ⟨some next,sccSourceInitial,Function.update extra (sccSourceSinkSlots slot) (flipped.map id)⟩ _ at child
  simpa only [extra,List.map_id,sccSourceSetLower,Function.update_idem,sccSourceCfg] using child

private def sccSourceFrameRun (f : SccSourceFields) (clear : f.reversed=[]) :
    let input := f.raw++sccSourceDivider::f.lower 52
    SccSourceRun (sccSourceCfg (some .copy) f)
      (sccSourceCfg (some (.sink sccSourceSinkEntry)) {f with lower := Function.update f.lower 52 input,reversed := []})
      (3*f.raw.length+4) := by
  intro input
  let copied : SccSourceFields := {f with reversed := f.raw.reverse}
  let marked : SccSourceFields := {copied with lower := Function.update f.lower 52 (sccSourceDivider::f.lower 52)}
  have copy := sccSourceCopy.run (host := sccSourceProgram) rfl rfl f.raw (sccSourceTapes f) rfl rfl
  change SccSourceRun (sccSourceCfg (some .copy) f)
    ⟨some .mark,sccSourceInitial,Function.update (sccSourceTapes f) 174 (f.raw.reverse++f.reversed)⟩ (2*f.raw.length+2) at copy
  simp only [clear,List.append_nil,sccSourceSetReversed] at copy
  have mark : SccSourceRun (sccSourceCfg (some .mark) copied) (sccSourceCfg (some .frame) marked) 1 := by
    apply sccSourceOne
    change some (⟨some .frame,sccSourceInitial,Function.update (sccSourceTapes copied) (sccSourceSinkSlots 52)
      (sccSourceDivider::sccSourceTapes copied (sccSourceSinkSlots 52))⟩ : SccSourceHost.Cfg)=_
    rw [sccSourceTapesLower,sccSourceSetLower]
    rfl
  have deliver := sccSourceFrame.runAll (host := sccSourceProgram) rfl f.raw.reverse (sccSourceTapes marked) rfl rfl
  change SccSourceRun (sccSourceCfg (some .frame) marked)
    ⟨some (.sink sccSourceSinkEntry),sccSourceInitial,Function.update
      (Function.update (sccSourceTapes marked) (sccSourceSinkSlots 52)
        ([]++f.raw.reverse.reverse++sccSourceDivider::f.lower 52)) 174 []⟩ (f.raw.reverse.length+1) at deliver
  simp only [List.nil_append,List.reverse_reverse,List.length_reverse,sccSourceSetLower,sccSourceSetReversed] at deliver
  have framed : SccSourceRun (sccSourceCfg (some .frame) marked)
      (sccSourceCfg (some (.sink sccSourceSinkEntry)) {f with lower := Function.update f.lower 52 input,reversed := []})
      (f.raw.length+1) := by
    simpa only [sccSourceCfg,marked,copied,Function.update_idem,input] using deliver
  have total := sccSourceThen (sccSourceThen copy mark) framed
  exact ⟨total.toEvalsTo,total.steps_le_m.trans (by
    change (2*f.raw.length+2)+1+(f.raw.length+1)≤_
    omega)⟩

private theorem sccSourceSinkTapes (raw : SccSourceWord) (lower : SccSourceLower) :
    StackIndexEmbedding.tapesAt sccSourceSinkSlots (fun i => (lower i).map id)
      (sccSourceTapes {raw})=sccSourceTapes {raw,lower} := by
  apply StackIndexEmbedding.tapesAt_map_id _ lower _ _
    (fun i => (sccSourceTapesLower {raw,lower} i).symm)
  intro p outside
  have high : ¬p.val<173 := by
    intro low
    exact outside ⟨p.val,low⟩ (Fin.ext rfl)
  simp only [sccSourceTapes,dite_eq_right high]

private noncomputable def sccSourceRunSink (raw : SccSourceWord) {first last : SccSourceSink.Cfg} {ticks : ℕ}
    (entry : first.l=some sccSourceSinkEntry) (startReg : first.var=SccSourceSink.initialState)
    (halted : last.l=none) (endReg : last.var=SccSourceSink.initialState)
    (run : EvalsToInTime SccSourceSink.step first (some last) ticks) :
    SccSourceRun (sccSourceCfg (some (.sink sccSourceSinkEntry)) {raw,lower := first.stk})
      (sccSourceCfg (some (.graph true SccSourceReverse.main)) {raw,lower := last.stk}) ticks := by
  let next := SccSourceLabel.graph true SccSourceReverse.main
  let extra := sccSourceTapes {raw}
  let lift := StackIndexEmbedding.mountedReturn sccSourceSinkSlots sccSourceSinkTag next extra
  have child := StackIndexEmbedding.mountedReturn_run sccSourceSinkSlots sccSourceSinkTag next extra
    (base := SccSourceSink.m) (host := sccSourceProgram) (fun _ => rfl) run
  have entered : lift first=sccSourceCfg (some (.sink sccSourceSinkEntry)) {raw,lower := first.stk} := by
    change (⟨some ((first.l.map SccSourceLabel.sink).getD next),sccSourceSinkTag.writeRegister first.var,
      StackIndexEmbedding.tapesAt sccSourceSinkSlots (fun i => (first.stk i).map id) extra⟩ : SccSourceHost.Cfg)=_
    rw [entry,startReg,sccSourceSinkTapes]
    rfl
  have returned : lift last=sccSourceCfg (some next) {raw,lower := last.stk} := by
    change (⟨some ((last.l.map SccSourceLabel.sink).getD next),sccSourceSinkTag.writeRegister last.var,
      StackIndexEmbedding.tapesAt sccSourceSinkSlots (fun i => (last.stk i).map id) extra⟩ : SccSourceHost.Cfg)=_
    rw [halted,endReg,sccSourceSinkTapes]
    rfl
  change SccSourceRun (lift first) (lift last) ticks at child
  rw [entered,returned] at child
  exact child

private theorem sccSourceClockMono (p : Polynomial ℕ) : Monotone p.eval := by
  intro x y fits
  change p.eval x≤p.eval y
  rw [Polynomial.eval_eq_sum_range,Polynomial.eval_eq_sum_range]
  exact Finset.sum_le_sum fun _ _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left fits _)

/-- Return original orientations with a polynomial in the graph and request word sizes. -/
noncomputable def steinerUnarySccSourceClock : Polynomial ℕ :=
  let X : Polynomial ℕ := Polynomial.X
  steinerUnarySccPreserverClock.comp (X+Polynomial.C 1)+steinerUnarySccSwapRowsClock+
    steinerUnarySccSwapRowsClock.comp (Polynomial.C 2*X^3+Polynomial.C 4*X^2)+Polynomial.C 9*X+Polynomial.C 9

/-- Compute the exact original-direction source-restricted preserver and retain the original raw graph. -/
noncomputable def steinerUnarySccSourceMachine_run {n : ℕ} (graph demands : List (SccSourceArc n))
    (suffix : SccSourceWord) :
    let raw := steinerUnarySccConnectorGraphWord graph
    let pairs := encodeSteinerUnaryCutRowStream demands
    let result := steinerUnarySccPreserverFinal false (graph.map Prod.swap) (demands.map Prod.swap) suffix
    let output := encodeSteinerUnaryCutRowStream (steinerUnarySccSourceRows graph demands)
    SccSourceRun (steinerUnarySccSourceStart raw pairs suffix)
      (steinerUnarySccSourceHalted raw result.stk output) (steinerUnarySccSourceClock.eval (raw.length+pairs.length)) := by
  intro raw pairs result output
  let revGraph := graph.map Prod.swap
  let revDemands := demands.map Prod.swap
  let revRaw := steinerUnarySccConnectorGraphWord revGraph
  let revPairs := encodeSteinerUnaryCutRowStream revDemands
  let framed := encodeSteinerUnarySccCondensation revGraph suffix
  let startFields : SccSourceFields := {lower := sccSourceLowerInput pairs suffix}
  let swapped : SccSourceFields := {startFields with raw := revRaw}
  let ordered : SccSourceFields := {swapped with lower := Function.update swapped.lower 63 revPairs}
  have transpose := sccSourceFlipGraph graph startFields false
  have order := sccSourceFlipRows demands swapped false
  have pairHere : Function.update swapped.lower 63 pairs=swapped.lower := Function.update_eq_self 63 swapped.lower
  change SccSourceRun (sccSourceCfg (some (.rows false SccSourceSwap.main)) {swapped with lower := Function.update swapped.lower 63 pairs})
    (sccSourceCfg (some .copy) ordered) _ at order
  rw [pairHere] at order
  have frame := sccSourceFrameRun ordered rfl
  have following : ordered.lower 52=suffix := by
    change Function.update (sccSourceLowerInput pairs suffix) 63 revPairs 52=suffix
    rw [Function.update_of_ne (by decide : (52 : Fin 173)≠63)]
    rfl
  have framedWord : revRaw++sccSourceDivider::ordered.lower 52=framed := by rw [following]; rfl
  have inputTapes : Function.update ordered.lower 52 framed=(steinerUnarySccPreserverStart false framed revPairs).stk := by
    rw [steinerUnarySccPreserverStart_stk]
    funext p
    change Function.update (Function.update (sccSourceLowerInput pairs suffix) 63 revPairs) 52 framed p=_
    by_cases graphPort : p=52
    · subst p
      rfl
    · rw [Function.update_of_ne graphPort]
      by_cases demandPort : p=63
      · subst p
        rfl
      · simp [sccSourceLowerInput,graphPort,demandPort]
  let ready word : SccSourceFields := {ordered with lower := Function.update ordered.lower 52 word,reversed := []}
  change SccSourceRun (sccSourceCfg (some .copy) ordered)
    (sccSourceCfg (some (.sink sccSourceSinkEntry)) (ready (revRaw++sccSourceDivider::ordered.lower 52))) (3*revRaw.length+4) at frame
  dsimp only [ready] at frame
  rw [framedWord,inputTapes] at frame
  have run := sccSourceRunSink revRaw rfl rfl rfl rfl (steinerUnarySccPreserverMachine_run false revGraph revDemands suffix)
  have restore := sccSourceFlipGraph revGraph {lower := result.stk} true
  have sameGraph : revGraph.map Prod.swap=graph := by
    simp [revGraph,List.map_map,Function.comp_def]
  change SccSourceRun (sccSourceCfg (some (.graph true SccSourceReverse.main)) {raw := revRaw,lower := result.stk})
    (sccSourceCfg (some (.rows true SccSourceSwap.main)) {raw := steinerUnarySccConnectorGraphWord (revGraph.map Prod.swap),lower := result.stk})
    (3*revRaw.length+2) at restore
  rw [sameGraph] at restore
  let paid := steinerUnarySccPreserverRows false revGraph revDemands
  let afterRestore : SccSourceFields := {raw,lower := result.stk}
  have resultHere : Function.update result.stk 70 (encodeSteinerUnaryCutRowStream paid)=result.stk :=
    Function.update_eq_self 70 result.stk
  have directions := sccSourceFlipRows paid afterRestore true
  change SccSourceRun (sccSourceCfg (some (.rows true SccSourceSwap.main))
    {afterRestore with lower := Function.update result.stk 70 (encodeSteinerUnaryCutRowStream paid)})
    (sccSourceCfg (some .finish) {afterRestore with lower := Function.update result.stk 70 output}) _ at directions
  rw [resultHere] at directions
  have finish : SccSourceRun (sccSourceCfg (some .finish) {afterRestore with lower := Function.update result.stk 70 output})
    (steinerUnarySccSourceHalted raw result.stk output) 1 := sccSourceOne rfl
  have all := sccSourceThen (sccSourceThen (sccSourceThen (sccSourceThen (sccSourceThen
    (sccSourceThen transpose order) frame) run) restore) directions) finish
  let size := raw.length+pairs.length
  have rawLength : revRaw.length=raw.length := steinerUnarySccConnectorGraphWord_swap_length graph
  have pairLength : revPairs.length=pairs.length := steinerUnaryCutRowStream_swap_length demands
  have childLength : (encodeSteinerUnarySccCondensation revGraph []).length+revPairs.length=size+1 := by
    change (revRaw++[sccSourceDivider]).length+revPairs.length=raw.length+pairs.length+1
    simp only [List.length_append,List.length_singleton,rawLength,pairLength]
    omega
  have rawFits : raw.length≤size := Nat.le_add_right _ _
  have dim : n≤size := by
    have shape : raw.length=n+1+(encodeSteinerUnaryCutRowStream graph).length := steinerUnarySccConnectorGraphWord_length graph
    omega
  have pairTick : steinerUnarySccSwapRowsClock.eval pairs.length≤steinerUnarySccSwapRowsClock.eval size :=
    sccSourceClockMono _ (Nat.le_add_left _ _)
  have outputFits : (encodeSteinerUnaryCutRowStream paid).length≤2*size^3+4*size^2 := by
    calc
      _ ≤ 2*n*(2*n+n^2) := steinerUnarySccPreserverRows_encoded_length_le false revGraph revDemands
      _ = 2*n^3+4*n^2 := by ring
      _ ≤ _ := Nat.add_le_add (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left dim 3))
        (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left dim 2))
  have outputTick : steinerUnarySccSwapRowsClock.eval (encodeSteinerUnaryCutRowStream paid).length≤
      steinerUnarySccSwapRowsClock.eval (2*size^3+4*size^2) :=
    sccSourceClockMono steinerUnarySccSwapRowsClock outputFits
  refine ⟨all.toEvalsTo,all.steps_le_m.trans ?_⟩
  change (3*raw.length+2)+steinerUnarySccSwapRowsClock.eval pairs.length+(3*revRaw.length+4)+
    steinerUnarySccPreserverClock.eval ((encodeSteinerUnarySccCondensation revGraph []).length+revPairs.length)+
    (3*revRaw.length+2)+steinerUnarySccSwapRowsClock.eval (encodeSteinerUnaryCutRowStream paid).length+1≤
      steinerUnarySccSourceClock.eval size
  rw [rawLength,childLength]
  simp only [steinerUnarySccSourceClock,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,
    Polynomial.eval_comp,Polynomial.eval_C,Polynomial.eval_X]
  omega

end OnlineReachabilityPreservers
