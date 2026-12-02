import OnlineReachabilityPreservers.SteinerUnaryThinChronologicalAdmission
import OnlineReachabilityPreservers.SteinerUnaryThinChronologicalRows

/-! Send the native admission history directly to the chronological row formatter. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev ThinOrderAdmit := steinerUnaryThinChronologicalAdmissionMachine
private abbrev ThinOrderFormat := steinerUnaryThinChronologicalRowsMachine
private abbrev ThinOrderSymbol := SteinerThinAdmissionSymbol
private abbrev ThinOrderWord := List ThinOrderSymbol
private abbrev ThinOrderGraph := List SteinerGraphSeedStartSymbol
private abbrev ThinOrderHistory := List SteinerForestScheduledLegEndpointSymbol
private abbrev ThinOrderPorts := Fin 89

private instance : Fintype ThinOrderAdmit.Λ := ThinOrderAdmit.ΛFin
private instance : Fintype ThinOrderFormat.Λ := ThinOrderFormat.ΛFin
private instance : Fintype ThinOrderAdmit.σ := ThinOrderAdmit.σFin
private instance : Fintype ThinOrderFormat.σ := ThinOrderFormat.σFin
private instance : Fintype ThinOrderSymbol := ThinOrderAdmit.Γk₀Fin

private inductive ThinOrderLabel where
  | admit (phase : ThinOrderAdmit.Λ)
  | format (phase : ThinOrderFormat.Λ)
  | finish
  deriving Fintype

private abbrev ThinOrderRegister := ThinOrderAdmit.σ × ThinOrderFormat.σ
private abbrev ThinOrderProgram :=
  StackMachineTag.Program ThinOrderPorts ThinOrderSymbol ThinOrderLabel ThinOrderRegister

private def thinOrderAdmitSlots : Fin 88 ↪ ThinOrderPorts := Fin.castAddEmb 1
private def thinOrderFormatSlots : Fin 6 ↪ ThinOrderPorts := ⟨![73,0,1,2,3,88],by decide⟩
private def thinOrderFormatEntry : ThinOrderLabel := .format ThinOrderFormat.main

private def thinOrderAdmitTag :
    StackMachineTag ThinOrderSymbol ThinOrderSymbol ThinOrderAdmit.Λ ThinOrderLabel
      ThinOrderAdmit.σ ThinOrderRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister := fun r => (r,ThinOrderFormat.initialState)
  readRegister := Prod.fst
  writeLabel := .admit
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def thinOrderFormatTag :
    StackMachineTag ThinOrderSymbol ThinOrderSymbol ThinOrderFormat.Λ ThinOrderLabel
      ThinOrderFormat.σ ThinOrderRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister := fun r => (ThinOrderAdmit.initialState,r)
  readRegister := Prod.snd
  writeLabel := .format
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def thinOrderProgram : ThinOrderLabel → ThinOrderProgram
  | .admit phase => StackIndexEmbedding.statement thinOrderAdmitSlots
      (thinOrderAdmitTag.returningStatement thinOrderFormatEntry (ThinOrderAdmit.m phase))
  | .format phase => StackIndexEmbedding.statement thinOrderFormatSlots
      (thinOrderFormatTag.returningStatement .finish (ThinOrderFormat.m phase))
  | .finish => halt

/-- The formatter reads the saved history in place and uses four cleared
work tapes. The final tape carries the chronological service rows. -/
abbrev steinerUnaryThinOrderedArrivalsMachine : FinTM2 where
  K := ThinOrderPorts
  k₀ := 87
  k₁ := 88
  Γ _ := ThinOrderSymbol
  Λ := ThinOrderLabel
  σ := ThinOrderRegister
  main := .admit ThinOrderAdmit.main
  initialState := (ThinOrderAdmit.initialState,ThinOrderFormat.initialState)
  m := thinOrderProgram

private abbrev ThinOrderHost := steinerUnaryThinOrderedArrivalsMachine
private abbrev ThinOrderRun (first last : ThinOrderHost.Cfg) (time : ℕ) :=
  EvalsToInTime ThinOrderHost.step first (some last) time

private def thinOrderTapes (admission : Fin 88 → ThinOrderWord) (output : ThinOrderGraph) :
    ThinOrderPorts → ThinOrderWord :=
  Fin.addCases (m := 88) (n := 1) (motive := fun _ => ThinOrderWord)
    admission (fun _ => output.map Sum.inl)

private def thinOrderCfg (phase : Option ThinOrderLabel) (admission : Fin 88 → ThinOrderWord)
    (output : ThinOrderGraph) : ThinOrderHost.Cfg :=
  ⟨phase,ThinOrderHost.initialState,thinOrderTapes admission output⟩

/-- The admission inputs occupy their usual tapes, with a typed carry on the service output tape. -/
def steinerUnaryThinOrderedArrivalsStart (graph : ThinOrderGraph) (bits : List Bool) (n : ℕ)
    (queue : ThinOrderWord) (suffix : ThinOrderGraph) : ThinOrderHost.Cfg :=
  thinOrderCfg (some ThinOrderHost.main)
    (steinerUnaryThinChronologicalAdmissionStart graph bits n [] queue).stk suffix

/-- The returned chart preserves the admission history and archive and carries the service stream. -/
def steinerUnaryThinOrderedArrivalsHalted (graph : ThinOrderGraph) (bits : List Bool) (n : ℕ)
    (history : ThinOrderHistory) (output : ThinOrderGraph) : ThinOrderHost.Cfg :=
  thinOrderCfg none (steinerUnaryThinChronologicalAdmissionHalted graph bits n history).stk output

private theorem thinOrderMountedAdmit (admission : Fin 88 → ThinOrderWord) (output : ThinOrderGraph) :
    StackIndexEmbedding.tapesAt thinOrderAdmitSlots admission (fun _ => output.map Sum.inl) =
      thinOrderTapes admission output := by
  funext port
  refine Fin.addCases (m := 88) (n := 1) ?_ ?_ port
  · intro j
    change (StackIndexEmbedding.tapesAt thinOrderAdmitSlots admission _) (thinOrderAdmitSlots j) = _
    rw [StackIndexEmbedding.tapesAt_image]
    simp only [thinOrderTapes,Fin.addCases_left]
  · intro j
    have off (i : Fin 88) : thinOrderAdmitSlots i ≠ Fin.natAdd 88 j := by
      intro eq
      have position := congrArg Fin.val eq
      change i.val = 88+j.val at position
      omega
    rw [StackIndexEmbedding.tapesAt_extra _ _ _ off]
    simp only [thinOrderTapes,Fin.addCases_right]

private theorem thinOrderMountedFormat (graph : ThinOrderGraph) (bits : List Bool) (n : ℕ)
    (history : ThinOrderHistory) (suffix output : ThinOrderGraph) :
    let admission := (steinerUnaryThinChronologicalAdmissionHalted graph bits n history).stk
    StackIndexEmbedding.tapesAt thinOrderFormatSlots
        ![history.map Sum.inr,[],[],[],[],output.map Sum.inl] (thinOrderTapes admission suffix) =
      thinOrderTapes admission output := by
  intro admission
  funext port
  by_cases mounted : ∃ j, thinOrderFormatSlots j=port
  · obtain ⟨j,rfl⟩ := mounted
    rw [StackIndexEmbedding.tapesAt_image]
    fin_cases j <;> rfl
  · have outside (j : Fin 6) : thinOrderFormatSlots j ≠ port := fun eq => mounted ⟨j,eq⟩
    rw [StackIndexEmbedding.tapesAt_extra _ _ _ outside]
    refine Fin.addCases (m := 88) (n := 1) ?_ ?_ port outside
    · intro i _
      simp only [thinOrderTapes,Fin.addCases_left]
    · intro i notMounted
      fin_cases i
      exact (notMounted 5 rfl).elim

private def thinOrderThen {first middle last : ThinOrderHost.Cfg} {m n : ℕ}
    (before : ThinOrderRun first middle m) (after : ThinOrderRun middle last n) : ThinOrderRun first last (m+n) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ before after

/-- A native run from the raw arrival queue emits exactly the admitted service rows
in arrival order, retaining the original graph, cutoff, count, history and carry. -/
noncomputable def steinerUnaryThinOrderedArrivalsMachine_run {n : ℕ}
    (graph requests : List (Fin n × Fin n)) (bits : List Bool) (suffix : ThinOrderGraph) :
    let graphWord := steinerUnaryOriginalLateGraph graph
    let kept := thinStandaloneArrivals graph.toFinset (binaryWordValue bits) requests
    let newest := kept.reverse
    let history := newest.flatMap steinerForestOriginalRoundArrivalWord
    let admissionTime := requests.length * steinerUnaryThinChronologicalPerArrival n graph.length
      bits.length graphWord.length requests.length+1
    let formatTime := (6*n*newest.length+3)+(3*(encodeSteinerUnaryCutRowStream newest).length+1)+1
    ThinOrderRun
      (steinerUnaryThinOrderedArrivalsStart graphWord bits n (steinerUnaryThinChronologicalQueue requests) suffix)
      (steinerUnaryThinOrderedArrivalsHalted graphWord bits n history (encodeSteinerUnaryCutRowStream kept++suffix))
      (admissionTime+formatTime+1) := by
  intro graphWord kept newest history admissionTime formatTime
  let rawStart := steinerUnaryThinChronologicalAdmissionStart graphWord bits n []
    (steinerUnaryThinChronologicalQueue requests)
  let saved := steinerUnaryThinChronologicalAdmissionHalted graphWord bits n history
  let afterAdmission := thinOrderCfg (some thinOrderFormatEntry) saved.stk suffix
  let output := encodeSteinerUnaryCutRowStream kept++suffix
  let finish := thinOrderCfg (some .finish) saved.stk output
  have admission := steinerUnaryThinChronologicalAdmissionMachine_run graph requests bits
  have admitted := StackIndexEmbedding.mountedReturn_run thinOrderAdmitSlots thinOrderAdmitTag thinOrderFormatEntry
    (fun _ => suffix.map Sum.inl) (base := ThinOrderAdmit.m) (host := thinOrderProgram) (fun _ => rfl) admission
  change ThinOrderRun ⟨some ThinOrderHost.main,ThinOrderHost.initialState,
      StackIndexEmbedding.tapesAt thinOrderAdmitSlots (fun i => (rawStart.stk i).map id) (fun _ => suffix.map Sum.inl)⟩
    ⟨some thinOrderFormatEntry,ThinOrderHost.initialState,
      StackIndexEmbedding.tapesAt thinOrderAdmitSlots (fun i => (saved.stk i).map id) (fun _ => suffix.map Sum.inl)⟩
    admissionTime at admitted
  simp only [List.map_id,thinOrderMountedAdmit] at admitted
  have formatter := steinerUnaryThinChronologicalRowsMachine_run newest suffix
  have chronological : newest.reverse = kept := List.reverse_reverse _
  simp only [chronological] at formatter
  have formatted := StackIndexEmbedding.mountedReturn_run thinOrderFormatSlots thinOrderFormatTag .finish
    (thinOrderTapes saved.stk suffix) (base := ThinOrderFormat.m) (host := thinOrderProgram) (fun _ => rfl) formatter
  change ThinOrderRun ⟨some thinOrderFormatEntry,ThinOrderHost.initialState,
      StackIndexEmbedding.tapesAt thinOrderFormatSlots (fun i =>
        ((![history.map Sum.inr,[],[],[],[],suffix.map Sum.inl] : Fin 6 → ThinOrderWord) i).map id)
        (thinOrderTapes saved.stk suffix)⟩
    ⟨some .finish,ThinOrderHost.initialState,StackIndexEmbedding.tapesAt thinOrderFormatSlots (fun i =>
        ((![history.map Sum.inr,[],[],[],[],output.map Sum.inl] : Fin 6 → ThinOrderWord) i).map id)
        (thinOrderTapes saved.stk suffix)⟩ formatTime at formatted
  simp only [List.map_id,saved,thinOrderMountedFormat] at formatted
  have halt : ThinOrderRun finish (steinerUnaryThinOrderedArrivalsHalted graphWord bits n history output) 1 :=
    ⟨⟨1,rfl⟩,le_rfl⟩
  have initialRun : ThinOrderRun (steinerUnaryThinOrderedArrivalsStart graphWord bits n
      (steinerUnaryThinChronologicalQueue requests) suffix) afterAdmission admissionTime := admitted
  have formatRun : ThinOrderRun afterAdmission finish formatTime := formatted
  exact thinOrderThen (thinOrderThen initialRun formatRun) halt

/-- The row handoff adds a quadratic allowance to the admission clock. -/
noncomputable def steinerUnaryThinOrderedArrivalsClock : Polynomial ℕ :=
  let x := Polynomial.X
  steinerUnaryThinChronologicalAdmissionClock+((6*x*x+3)+(3*(2*x*x)+1)+1)+1

theorem steinerUnaryThinOrderedArrivalsTime_le {n : ℕ} (graph requests : List (Fin n × Fin n))
    (bits : List Bool) (size : ℕ) (nLe : n≤size) (graphLe : graph.length≤size)
    (bitsLe : bits.length≤size) (bytesLe : (steinerUnaryOriginalLateGraph graph).length≤size)
    (countLe : requests.length≤size) :
    let kept := thinStandaloneArrivals graph.toFinset (binaryWordValue bits) requests
    let admission := requests.length * steinerUnaryThinChronologicalPerArrival n graph.length
      bits.length (steinerUnaryOriginalLateGraph graph).length requests.length+1
    let format := (6*n*kept.reverse.length+3)+(3*(encodeSteinerUnaryCutRowStream kept.reverse).length+1)+1
    admission+format+1 ≤ steinerUnaryThinOrderedArrivalsClock.eval size := by
  intro kept admission format
  have admits := steinerUnaryThinChronologicalAdmissionTime_le n graph.length bits.length
    (steinerUnaryOriginalLateGraph graph).length requests.length size nLe graphLe bitsLe bytesLe countLe
  let eligible := requests.filter (fun d => decide ((reachInterval graph.toFinset d).card≤binaryWordValue bits))
  have keptCount : kept.reverse.length ≤ size := by
    rw [List.length_reverse]
    change (distinctNonselfTrace eligible).length≤size
    rw [← List.toFinset_card_of_nodup (distinctNonselfTrace_nodup eligible)]
    have included : (distinctNonselfTrace eligible).toFinset⊆eligible.toFinset := fun _ member =>
      List.mem_toFinset.mpr (mem_distinctNonselfTrace.mp (List.mem_toFinset.mp member)).1
    exact ((Finset.card_le_card included).trans (List.toFinset_card_le eligible)).trans
      ((List.length_filter_le ..).trans countLe)
  have bytes : (encodeSteinerUnaryCutRowStream kept.reverse).length ≤ 2*size*size :=
    (encodeSteinerUnaryCutRowStream_length_le _).trans (Nat.mul_le_mul (Nat.mul_le_mul_left 2 nLe) keptCount)
  have formatLe : format ≤ (6*size*size+3)+(3*(2*size*size)+1)+1 := by
    unfold format
    gcongr
  simp only [steinerUnaryThinOrderedArrivalsClock,Polynomial.eval_add,Polynomial.eval_mul,
    Polynomial.eval_X,Polynomial.eval_ofNat,Polynomial.eval_one]
  exact Nat.add_le_add_right (Nat.add_le_add admits formatLe) 1

end OnlineReachabilityPreservers
