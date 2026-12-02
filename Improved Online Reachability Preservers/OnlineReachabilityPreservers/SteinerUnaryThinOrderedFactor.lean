import OnlineReachabilityPreservers.SteinerUnaryThinOrderedArrivals
import OnlineReachabilityPreservers.SteinerUnaryThinRawFactor

/-! Keep the chronological service rows and form the factor from the saved input fields. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev OrderedFactorRows := steinerUnaryThinOrderedArrivalsMachine
private abbrev OrderedFactorCompute := steinerUnaryThinRawFactorMachine
private abbrev OrderedFactorSymbol := SteinerThinAdmissionSymbol
private abbrev OrderedFactorWord := List OrderedFactorSymbol
private abbrev OrderedFactorGraph := List SteinerGraphSeedStartSymbol
private abbrev OrderedFactorHistory := List SteinerForestScheduledLegEndpointSymbol
private abbrev OrderedFactorPorts := Fin 90

private instance : Fintype OrderedFactorRows.Λ := OrderedFactorRows.ΛFin
private instance : Fintype OrderedFactorCompute.Λ := OrderedFactorCompute.ΛFin
private instance : Fintype OrderedFactorRows.σ := OrderedFactorRows.σFin
private instance : Fintype OrderedFactorCompute.σ := OrderedFactorCompute.σFin
private instance : Fintype OrderedFactorSymbol := OrderedFactorRows.Γk₀Fin

private inductive OrderedFactorLabel where
  | rows (phase : OrderedFactorRows.Λ)
  | factor (phase : OrderedFactorCompute.Λ)
  | finish
  deriving Fintype

private abbrev OrderedFactorRegister := OrderedFactorRows.σ × OrderedFactorCompute.σ
private abbrev OrderedFactorProgram :=
  StackMachineTag.Program OrderedFactorPorts OrderedFactorSymbol OrderedFactorLabel OrderedFactorRegister

private def orderedFactorRowsSlots : Fin 89 ↪ OrderedFactorPorts := Fin.castAddEmb 1
private def orderedFactorComputeSlots : Fin 8 ↪ OrderedFactorPorts := ⟨![83,84,0,1,2,3,4,89],by decide⟩
private def orderedFactorComputeEntry : OrderedFactorLabel := .factor OrderedFactorCompute.main

private def orderedFactorRowsTag :
    StackMachineTag OrderedFactorSymbol OrderedFactorSymbol OrderedFactorRows.Λ OrderedFactorLabel
      OrderedFactorRows.σ OrderedFactorRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister := fun r => (r,OrderedFactorCompute.initialState)
  readRegister := Prod.fst
  writeLabel := .rows
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def orderedFactorComputeTag :
    StackMachineTag SteinerGraphSeedStartSymbol OrderedFactorSymbol OrderedFactorCompute.Λ OrderedFactorLabel
      OrderedFactorCompute.σ OrderedFactorRegister where
  writeSymbol := Sum.inl
  readSymbol := Sum.elim some (fun _ => none)
  writeRegister := fun r => (OrderedFactorRows.initialState,r)
  readRegister := Prod.snd
  writeLabel := .factor
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def orderedFactorProgram : OrderedFactorLabel → OrderedFactorProgram
  | .rows phase => StackIndexEmbedding.statement orderedFactorRowsSlots
      (orderedFactorRowsTag.returningStatement orderedFactorComputeEntry (OrderedFactorRows.m phase))
  | .factor phase => StackIndexEmbedding.statement orderedFactorComputeSlots
      (orderedFactorComputeTag.returningStatement .finish (OrderedFactorCompute.m phase))
  | .finish => halt

/-- Prepare the chronological rows and the clipped-cutoff factor on one frame.
The factor stage uses only the cutoff and count archive and cleared work tapes. -/
abbrev steinerUnaryThinOrderedFactorMachine : FinTM2 where
  K := OrderedFactorPorts
  k₀ := 87
  k₁ := 88
  Γ _ := OrderedFactorSymbol
  Λ := OrderedFactorLabel
  σ := OrderedFactorRegister
  main := .rows OrderedFactorRows.main
  initialState := (OrderedFactorRows.initialState,OrderedFactorCompute.initialState)
  m := orderedFactorProgram

private abbrev OrderedFactorHost := steinerUnaryThinOrderedFactorMachine
private abbrev OrderedFactorRun (first last : OrderedFactorHost.Cfg) (time : ℕ) :=
  EvalsToInTime OrderedFactorHost.step first (some last) time

private def orderedFactorBits (bits : List Bool) : OrderedFactorWord :=
  bits.map (fun b => Sum.inl (steinerGraphSeedWordSymbol (some b)))

private def orderedFactorTapes (rows : Fin 89 → OrderedFactorWord) (factor : List Bool) :
    OrderedFactorPorts → OrderedFactorWord :=
  Fin.addCases (m := 89) (n := 1) (motive := fun _ => OrderedFactorWord) rows (fun _ => orderedFactorBits factor)

private def orderedFactorCfg (phase : Option OrderedFactorLabel) (rows : Fin 89 → OrderedFactorWord)
    (factor : List Bool) : OrderedFactorHost.Cfg :=
  ⟨phase,OrderedFactorHost.initialState,orderedFactorTapes rows factor⟩

def steinerUnaryThinOrderedFactorStart (graph : OrderedFactorGraph) (bits : List Bool) (n : ℕ)
    (queue : OrderedFactorWord) (suffix : OrderedFactorGraph) : OrderedFactorHost.Cfg :=
  orderedFactorCfg (some OrderedFactorHost.main) (steinerUnaryThinOrderedArrivalsStart graph bits n queue suffix).stk []

def steinerUnaryThinOrderedFactorHalted (graph : OrderedFactorGraph) (bits : List Bool) (n : ℕ)
    (history : OrderedFactorHistory) (output : OrderedFactorGraph) (factor : Nat) : OrderedFactorHost.Cfg :=
  orderedFactorCfg none (steinerUnaryThinOrderedArrivalsHalted graph bits n history output).stk factor.bits

private theorem orderedFactorMountedRows (rows : Fin 89 → OrderedFactorWord) :
    StackIndexEmbedding.tapesAt orderedFactorRowsSlots rows (fun _ => []) = orderedFactorTapes rows [] := by
  funext port
  refine Fin.addCases (m := 89) (n := 1) ?_ ?_ port
  · intro j
    change (StackIndexEmbedding.tapesAt orderedFactorRowsSlots rows _) (orderedFactorRowsSlots j) = _
    rw [StackIndexEmbedding.tapesAt_image]
    simp only [orderedFactorTapes,Fin.addCases_left]
  · intro j
    have off (i : Fin 89) : orderedFactorRowsSlots i ≠ Fin.natAdd 89 j := by
      intro eq
      have position := congrArg Fin.val eq
      change i.val=89+j.val at position
      omega
    rw [StackIndexEmbedding.tapesAt_extra _ _ _ off]
    simp only [orderedFactorTapes,Fin.addCases_right,orderedFactorBits,List.map_nil]

private theorem orderedFactorMountedCompute (graph : OrderedFactorGraph) (bits : List Bool) (n : ℕ)
    (history : OrderedFactorHistory) (output : OrderedFactorGraph) (factor : List Bool) :
    let rows := (steinerUnaryThinOrderedArrivalsHalted graph bits n history output).stk
    let tally := (List.replicate n (steinerGraphSeedWordSymbol (some true))).map Sum.inl
    StackIndexEmbedding.tapesAt orderedFactorComputeSlots
      ![orderedFactorBits bits,tally,[],[],[],[],[],orderedFactorBits factor] (orderedFactorTapes rows []) =
      orderedFactorTapes rows factor := by
  intro rows tally
  funext port
  by_cases mounted : ∃ i, orderedFactorComputeSlots i=port
  · obtain ⟨i,rfl⟩ := mounted
    rw [StackIndexEmbedding.tapesAt_image]
    fin_cases i <;> rfl
  · have outside (i : Fin 8) : orderedFactorComputeSlots i ≠ port := fun eq => mounted ⟨i,eq⟩
    rw [StackIndexEmbedding.tapesAt_extra _ _ _ outside]
    refine Fin.addCases (m := 89) (n := 1) ?_ ?_ port outside
    · intro i _
      simp only [orderedFactorTapes,Fin.addCases_left]
    · intro i off
      fin_cases i
      exact (off 7 rfl).elim

private def orderedFactorThen {first middle last : OrderedFactorHost.Cfg} {m n : ℕ}
    (before : OrderedFactorRun first middle m) (after : OrderedFactorRun middle last n) : OrderedFactorRun first last (m+n) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ before after

/-- The queued trace produces chronological admitted rows and the factor at
the clipped cutoff, with the original words and the typed suffix retained. -/
noncomputable def steinerUnaryThinOrderedFactorMachine_run {n : ℕ}
    (graph requests : List (Fin n × Fin n)) (bits : List Bool) (suffix : OrderedFactorGraph) :
    let graphWord := steinerUnaryOriginalLateGraph graph
    let kept := thinStandaloneArrivals graph.toFinset (binaryWordValue bits) requests
    let history := kept.reverse.flatMap steinerForestOriginalRoundArrivalWord
    let factor := thinRoundingFactor n (min n (binaryWordValue bits))
    let admissionTime := requests.length * steinerUnaryThinChronologicalPerArrival n graph.length
      bits.length graphWord.length requests.length+1
    let formatTime := (6*n*kept.reverse.length+3)+(3*(encodeSteinerUnaryCutRowStream kept.reverse).length+1)+1
    OrderedFactorRun
      (steinerUnaryThinOrderedFactorStart graphWord bits n (steinerUnaryThinChronologicalQueue requests) suffix)
      (steinerUnaryThinOrderedFactorHalted graphWord bits n history (encodeSteinerUnaryCutRowStream kept++suffix) factor)
      ((admissionTime+formatTime+1)+((2*n+7)*bits.length+28*n+31)+1) := by
  intro graphWord kept history factor admissionTime formatTime
  let queue := steinerUnaryThinChronologicalQueue requests
  let output := encodeSteinerUnaryCutRowStream kept++suffix
  let first := steinerUnaryThinOrderedArrivalsStart graphWord bits n queue suffix
  let ordered := steinerUnaryThinOrderedArrivalsHalted graphWord bits n history output
  let afterRows := orderedFactorCfg (some orderedFactorComputeEntry) ordered.stk []
  let afterFactor := orderedFactorCfg (some .finish) ordered.stk factor.bits
  have rows := steinerUnaryThinOrderedArrivalsMachine_run graph requests bits suffix
  have read := StackIndexEmbedding.mountedReturn_run orderedFactorRowsSlots orderedFactorRowsTag orderedFactorComputeEntry
    (fun _ => []) (base := OrderedFactorRows.m) (host := orderedFactorProgram) (fun _ => rfl) rows
  change OrderedFactorRun ⟨some OrderedFactorHost.main,OrderedFactorHost.initialState,StackIndexEmbedding.tapesAt
      orderedFactorRowsSlots (fun i => (first.stk i).map id) (fun _ => [])⟩
    ⟨some orderedFactorComputeEntry,OrderedFactorHost.initialState,StackIndexEmbedding.tapesAt
      orderedFactorRowsSlots (fun i => (ordered.stk i).map id) (fun _ => [])⟩ (admissionTime+formatTime+1) at read
  simp only [List.map_id,orderedFactorMountedRows] at read
  let cfStart := steinerUnaryThinRawFactorStart bits n
  let cfStop := steinerUnaryThinRawFactorHalted bits n factor
  let tally : OrderedFactorWord := (List.replicate n (steinerGraphSeedWordSymbol (some true))).map Sum.inl
  have startTapes : (fun i => (cfStart.stk i).map Sum.inl) =
      ![orderedFactorBits bits,tally,[],[],[],[],[],orderedFactorBits []] := by
    funext i
    fin_cases i <;> try rfl
    change (bits.map (fun b => steinerGraphSeedWordSymbol (some b))).map Sum.inl = orderedFactorBits bits
    rw [List.map_map]
    rfl
  have stopTapes : (fun i => (cfStop.stk i).map Sum.inl) =
      ![orderedFactorBits bits,tally,[],[],[],[],[],orderedFactorBits factor.bits] := by
    funext i
    fin_cases i <;> try rfl
    · change (bits.map (fun b => steinerGraphSeedWordSymbol (some b))).map Sum.inl = orderedFactorBits bits
      rw [List.map_map]
      rfl
    · change (factor.bits.map (fun b => steinerGraphSeedWordSymbol (some b))).map Sum.inl = orderedFactorBits factor.bits
      rw [List.map_map]
      rfl
  have made := StackIndexEmbedding.mountedReturn_run orderedFactorComputeSlots orderedFactorComputeTag .finish
    (orderedFactorTapes ordered.stk []) (base := OrderedFactorCompute.m) (host := orderedFactorProgram) (fun _ => rfl)
    (steinerUnaryThinRawFactorMachine_run bits n)
  change OrderedFactorRun ⟨some orderedFactorComputeEntry,OrderedFactorHost.initialState,
      StackIndexEmbedding.tapesAt orderedFactorComputeSlots (fun i => (cfStart.stk i).map Sum.inl)
        (orderedFactorTapes ordered.stk [])⟩
    ⟨some .finish,OrderedFactorHost.initialState,StackIndexEmbedding.tapesAt orderedFactorComputeSlots
      (fun i => (cfStop.stk i).map Sum.inl) (orderedFactorTapes ordered.stk [])⟩ _ at made
  rw [startTapes,stopTapes] at made
  simp only [ordered,tally,orderedFactorMountedCompute] at made
  have finish : OrderedFactorRun afterFactor
      (steinerUnaryThinOrderedFactorHalted graphWord bits n history output factor) 1 := ⟨⟨1,rfl⟩,le_rfl⟩
  have readExact : OrderedFactorRun
      (steinerUnaryThinOrderedFactorStart graphWord bits n queue suffix) afterRows (admissionTime+formatTime+1) := read
  have factorExact : OrderedFactorRun afterRows afterFactor ((2*n+7)*bits.length+28*n+31) := made
  exact orderedFactorThen (orderedFactorThen readExact factorExact) finish

/-- Clipping leaves the admitted trace unchanged. -/
theorem thinStandaloneArrivals_clip {n : ℕ} (G : Arcs (Fin n)) (requests : List (Fin n × Fin n)) (τ : ℕ) :
    thinStandaloneArrivals G (min n τ) requests = thinStandaloneArrivals G τ requests := by
  unfold thinStandaloneArrivals
  congr 1
  apply List.filter_congr
  intro d _
  rw [min_comm n τ]
  have exactCut := thinInterval_clipped_iff G d τ
  by_cases thin : (reachInterval G d).card ≤ τ
  · simp only [thin,exactCut.mpr thin,decide_true]
  · have wide : ¬ (reachInterval G d).card ≤ min τ n := fun h => thin (exactCut.mp h)
    simp only [thin,wide,decide_false]

/-- Forming the factor adds a quadratic term to the admission and row clock. -/
noncomputable def steinerUnaryThinOrderedFactorClock : Polynomial ℕ :=
  let x := Polynomial.X
  steinerUnaryThinOrderedArrivalsClock+((2*x+7)*x+28*x+31)+1

theorem steinerUnaryThinOrderedFactorTime_le {n : ℕ} (graph requests : List (Fin n × Fin n))
    (bits : List Bool) (size : ℕ) (nLe : n≤size) (graphLe : graph.length≤size)
    (bitsLe : bits.length≤size) (bytesLe : (steinerUnaryOriginalLateGraph graph).length≤size)
    (countLe : requests.length≤size) :
    let kept := thinStandaloneArrivals graph.toFinset (binaryWordValue bits) requests
    let admission := requests.length * steinerUnaryThinChronologicalPerArrival n graph.length
      bits.length (steinerUnaryOriginalLateGraph graph).length requests.length+1
    let format := (6*n*kept.reverse.length+3)+(3*(encodeSteinerUnaryCutRowStream kept.reverse).length+1)+1
    (admission+format+1)+((2*n+7)*bits.length+28*n+31)+1 ≤ steinerUnaryThinOrderedFactorClock.eval size := by
  intro kept admission format
  have rows := steinerUnaryThinOrderedArrivalsTime_le graph requests bits size nLe graphLe bitsLe bytesLe countLe
  have factor : (2*n+7)*bits.length+28*n+31 ≤ (2*size+7)*size+28*size+31 := by
    gcongr
  simp only [steinerUnaryThinOrderedFactorClock,Polynomial.eval_add,Polynomial.eval_mul,
    Polynomial.eval_X,Polynomial.eval_ofNat,Polynomial.eval_one]
  exact Nat.add_le_add_right (Nat.add_le_add rows factor) 1

end OnlineReachabilityPreservers
