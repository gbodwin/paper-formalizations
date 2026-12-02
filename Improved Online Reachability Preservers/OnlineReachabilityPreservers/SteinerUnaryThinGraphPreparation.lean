import OnlineReachabilityPreservers.SteinerUnaryThinArcRowCount
import OnlineReachabilityPreservers.SteinerUnaryThinOrderedFactor
import OnlineReachabilityPreservers.SteinerUnaryThinRawArcRows

/-! Prepare the original graph and chronological service fields on a single frame. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev ThinPrepRows := steinerUnaryThinOrderedFactorMachine
private abbrev ThinPrepCanon := steinerUnaryThinRawArcRowsMachine
private abbrev ThinPrepCount := steinerUnaryThinArcRowCountMachine
private abbrev ThinPrepSymbol := SteinerThinAdmissionSymbol
private abbrev ThinPrepWord := List ThinPrepSymbol
private abbrev ThinPrepGraph := List SteinerGraphSeedStartSymbol
private abbrev ThinPrepHistory := List SteinerForestScheduledLegEndpointSymbol
private abbrev ThinPrepPorts := Fin 93

private instance : Fintype ThinPrepRows.Λ := ThinPrepRows.ΛFin
private instance : Fintype ThinPrepCanon.Λ := ThinPrepCanon.ΛFin
private instance : Fintype ThinPrepCount.Λ := ThinPrepCount.ΛFin
private instance : Fintype ThinPrepRows.σ := ThinPrepRows.σFin
private instance : Fintype ThinPrepCanon.σ := ThinPrepCanon.σFin
private instance : Fintype ThinPrepCount.σ := ThinPrepCount.σFin
private instance : Fintype ThinPrepSymbol := ThinPrepRows.Γk₀Fin

private inductive ThinPrepLabel where
  | rows (phase : ThinPrepRows.Λ)
  | canonical (phase : ThinPrepCanon.Λ)
  | count (phase : ThinPrepCount.Λ)
  | finish
  deriving Fintype

private abbrev ThinPrepRegister := ThinPrepRows.σ × ThinPrepCanon.σ × ThinPrepCount.σ
private abbrev ThinPrepProgram :=
  StackMachineTag.Program ThinPrepPorts ThinPrepSymbol ThinPrepLabel ThinPrepRegister

private def thinPrepRowsSlots : Fin 90 ↪ ThinPrepPorts := Fin.castAddEmb 3
private def thinPrepCanonSlots : Fin 11 ↪ ThinPrepPorts := ⟨![82,90,0,1,2,3,4,5,6,7,8],by decide⟩
private def thinPrepCountSlots : Fin 4 ↪ ThinPrepPorts := ⟨![90,91,92,0],by decide⟩
private def thinPrepCanonEntry : ThinPrepLabel := .canonical ThinPrepCanon.main
private def thinPrepCountEntry : ThinPrepLabel := .count ThinPrepCount.main

private def thinPrepRowsTag :
    StackMachineTag ThinPrepSymbol ThinPrepSymbol ThinPrepRows.Λ ThinPrepLabel ThinPrepRows.σ ThinPrepRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister := fun state => (state,ThinPrepCanon.initialState,ThinPrepCount.initialState)
  readRegister := Prod.fst
  writeLabel := .rows
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def thinPrepCanonTag :
    StackMachineTag SteinerGraphSeedStartSymbol ThinPrepSymbol ThinPrepCanon.Λ ThinPrepLabel
      ThinPrepCanon.σ ThinPrepRegister where
  writeSymbol := Sum.inl
  readSymbol := Sum.elim some (fun _ => none)
  writeRegister := fun state => (ThinPrepRows.initialState,state,ThinPrepCount.initialState)
  readRegister := fun state => state.2.1
  writeLabel := .canonical
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def thinPrepCountTag :
    StackMachineTag SteinerGraphSeedStartSymbol ThinPrepSymbol ThinPrepCount.Λ ThinPrepLabel
      ThinPrepCount.σ ThinPrepRegister where
  writeSymbol := Sum.inl
  readSymbol := Sum.elim some (fun _ => none)
  writeRegister := fun state => (ThinPrepRows.initialState,ThinPrepCanon.initialState,state)
  readRegister := fun state => state.2.2
  writeLabel := .count
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def thinPrepProgram : ThinPrepLabel → ThinPrepProgram
  | .rows phase => StackIndexEmbedding.statement thinPrepRowsSlots
      (thinPrepRowsTag.returningStatement thinPrepCanonEntry (ThinPrepRows.m phase))
  | .canonical phase => StackIndexEmbedding.statement thinPrepCanonSlots
      (thinPrepCanonTag.returningStatement thinPrepCountEntry (ThinPrepCanon.m phase))
  | .count phase => StackIndexEmbedding.statement thinPrepCountSlots
      (thinPrepCountTag.returningStatement .finish (ThinPrepCount.m phase))
  | .finish => halt

/-- Keep the raw graph, ordered admitted rows and factor. Canonicalization
and counting pass the arc word on one physical tape. -/
abbrev steinerUnaryThinGraphPreparationMachine : FinTM2 where
  K := ThinPrepPorts
  k₀ := 87
  k₁ := 88
  Γ _ := ThinPrepSymbol
  Λ := ThinPrepLabel
  σ := ThinPrepRegister
  main := .rows ThinPrepRows.main
  initialState := (ThinPrepRows.initialState,ThinPrepCanon.initialState,ThinPrepCount.initialState)
  m := thinPrepProgram

private abbrev ThinPrepHost := steinerUnaryThinGraphPreparationMachine
private abbrev ThinPrepRun (first last : ThinPrepHost.Cfg) (time : ℕ) :=
  EvalsToInTime ThinPrepHost.step first (some last) time

private def thinPrepTapes (base : Fin 90 → ThinPrepWord) (canonical reversal tally : ThinPrepGraph) :
    ThinPrepPorts → ThinPrepWord :=
  Fin.addCases (m := 90) (n := 3) (motive := fun _ => ThinPrepWord) base
    ![canonical.map Sum.inl,reversal.map Sum.inl,tally.map Sum.inl]

private def thinPrepCfg (phase : Option ThinPrepLabel) (base : Fin 90 → ThinPrepWord)
    (canonical reversal tally : ThinPrepGraph) : ThinPrepHost.Cfg :=
  ⟨phase,ThinPrepHost.initialState,thinPrepTapes base canonical reversal tally⟩

private def thinPrepArcTally (m : ℕ) : ThinPrepGraph := List.replicate m (steinerGraphSeedWordSymbol (some true))

def steinerUnaryThinGraphPreparationStart (graph : ThinPrepGraph) (bits : List Bool) (n : ℕ)
    (queue : ThinPrepWord) (suffix : ThinPrepGraph) : ThinPrepHost.Cfg :=
  thinPrepCfg (some ThinPrepHost.main) (steinerUnaryThinOrderedFactorStart graph bits n queue suffix).stk [] [] []

def steinerUnaryThinGraphPreparationHalted (graph : ThinPrepGraph) (bits : List Bool) (n : ℕ)
    (history : ThinPrepHistory) (output : ThinPrepGraph) (factor : ℕ) (canonical : ThinPrepGraph) (m : ℕ) :
    ThinPrepHost.Cfg :=
  thinPrepCfg none (steinerUnaryThinOrderedFactorHalted graph bits n history output factor).stk
    canonical canonical.reverse (thinPrepArcTally m)

private theorem thinPrepMountRows (base : Fin 90 → ThinPrepWord) :
    StackIndexEmbedding.tapesAt thinPrepRowsSlots base (fun _ => []) = thinPrepTapes base [] [] [] := by
  funext port
  refine Fin.addCases (m := 90) (n := 3) ?_ ?_ port
  · intro j
    change (StackIndexEmbedding.tapesAt thinPrepRowsSlots base _) (thinPrepRowsSlots j)=_
    rw [StackIndexEmbedding.tapesAt_image]
    simp only [thinPrepTapes,Fin.addCases_left]
  · intro j
    have off (i : Fin 90) : thinPrepRowsSlots i ≠ Fin.natAdd 90 j := by
      intro eq
      have place := congrArg Fin.val eq
      change i.val=90+j.val at place
      omega
    rw [StackIndexEmbedding.tapesAt_extra _ _ _ off]
    fin_cases j <;> rfl

private theorem thinPrepMountCanon (graph : ThinPrepGraph) (bits : List Bool) (n : ℕ)
    (history : ThinPrepHistory) (output : ThinPrepGraph) (factor : ℕ) (canonical : ThinPrepGraph) :
    let base := (steinerUnaryThinOrderedFactorHalted graph bits n history output factor).stk
    StackIndexEmbedding.tapesAt thinPrepCanonSlots ![graph.map Sum.inl,canonical.map Sum.inl,[],[],[],[],[],[],[],[],[]]
      (thinPrepTapes base [] [] []) = thinPrepTapes base canonical [] [] := by
  intro base
  funext port
  by_cases mounted : ∃ i, thinPrepCanonSlots i=port
  · obtain ⟨i,rfl⟩ := mounted
    rw [StackIndexEmbedding.tapesAt_image]
    fin_cases i <;> rfl
  · have outside (i : Fin 11) : thinPrepCanonSlots i≠port := fun eq => mounted ⟨i,eq⟩
    rw [StackIndexEmbedding.tapesAt_extra _ _ _ outside]
    refine Fin.addCases (m := 90) (n := 3) ?_ ?_ port outside
    · intro i _
      simp only [thinPrepTapes,Fin.addCases_left]
    · intro i off
      fin_cases i
      · exact (off 1 rfl).elim
      · rfl
      · rfl

private theorem thinPrepMountCount (graph : ThinPrepGraph) (bits : List Bool) (n : ℕ)
    (history : ThinPrepHistory) (output : ThinPrepGraph) (factor : ℕ) (canonical reversal tally : ThinPrepGraph) :
    let base := (steinerUnaryThinOrderedFactorHalted graph bits n history output factor).stk
    StackIndexEmbedding.tapesAt thinPrepCountSlots
      ![canonical.map Sum.inl,reversal.map Sum.inl,tally.map Sum.inl,[]] (thinPrepTapes base canonical [] []) =
        thinPrepTapes base canonical reversal tally := by
  intro base
  funext port
  by_cases mounted : ∃ i, thinPrepCountSlots i=port
  · obtain ⟨i,rfl⟩ := mounted
    rw [StackIndexEmbedding.tapesAt_image]
    fin_cases i <;> rfl
  · have outside (i : Fin 4) : thinPrepCountSlots i≠port := fun eq => mounted ⟨i,eq⟩
    rw [StackIndexEmbedding.tapesAt_extra _ _ _ outside]
    refine Fin.addCases (m := 90) (n := 3) ?_ ?_ port outside
    · intro i _
      simp only [thinPrepTapes,Fin.addCases_left]
    · intro i off
      fin_cases i
      · exact (off 0 rfl).elim
      · exact (off 1 rfl).elim
      · exact (off 2 rfl).elim

private def thinPrepThen {first middle last : ThinPrepHost.Cfg} {m n : ℕ}
    (before : ThinPrepRun first middle m) (after : ThinPrepRun middle last n) : ThinPrepRun first last (m+n) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ before after

/-- One native run returns chronological admitted requests, the exact factor,
and the canonical graph rows in both byte orders with their distinct-arc count. -/
noncomputable def steinerUnaryThinGraphPreparationMachine_run {n : ℕ}
    (graph requests : List (Fin n × Fin n)) (bits : List Bool) (suffix : ThinPrepGraph) :
    let raw := steinerUnaryOriginalLateGraph graph
    let kept := thinStandaloneArrivals graph.toFinset (binaryWordValue bits) requests
    let history := kept.reverse.flatMap steinerForestOriginalRoundArrivalWord
    let factor := thinRoundingFactor n (min n (binaryWordValue bits))
    let arcs := encodeSteinerUnaryCutRowStream (steinerPresentArcQueries graph.toFinset)
    let admission := requests.length*steinerUnaryThinChronologicalPerArrival n graph.length bits.length raw.length requests.length+1
    let format := (6*n*kept.reverse.length+3)+(3*(encodeSteinerUnaryCutRowStream kept.reverse).length+1)+1
    let rowsTime := (admission+format+1)+((2*n+7)*bits.length+28*n+31)+1
    let graphTime := (3*raw.length+3)+steinerUnaryCanonicalArcTime raw.length+1
    ThinPrepRun (steinerUnaryThinGraphPreparationStart raw bits n (steinerUnaryThinChronologicalQueue requests) suffix)
      (steinerUnaryThinGraphPreparationHalted raw bits n history (encodeSteinerUnaryCutRowStream kept++suffix) factor
        arcs graph.toFinset.card)
      (rowsTime+graphTime+(2*arcs.length+2)+1) := by
  intro raw kept history factor arcs admission format rowsTime graphTime
  let queue := steinerUnaryThinChronologicalQueue requests
  let output := encodeSteinerUnaryCutRowStream kept++suffix
  let before := steinerUnaryThinOrderedFactorStart raw bits n queue suffix
  let ready := steinerUnaryThinOrderedFactorHalted raw bits n history output factor
  let afterRows := thinPrepCfg (some thinPrepCanonEntry) ready.stk [] [] []
  let afterGraph := thinPrepCfg (some thinPrepCountEntry) ready.stk arcs [] []
  let afterCount := thinPrepCfg (some .finish) ready.stk arcs arcs.reverse (thinPrepArcTally graph.toFinset.card)
  have rows := StackIndexEmbedding.mountedReturn_run thinPrepRowsSlots thinPrepRowsTag thinPrepCanonEntry
    (fun _ => []) (base := ThinPrepRows.m) (host := thinPrepProgram) (fun _ => rfl)
    (steinerUnaryThinOrderedFactorMachine_run graph requests bits suffix)
  change ThinPrepRun ⟨some ThinPrepHost.main,ThinPrepHost.initialState,StackIndexEmbedding.tapesAt
      thinPrepRowsSlots (fun i => (before.stk i).map id) (fun _ => [])⟩
    ⟨some thinPrepCanonEntry,ThinPrepHost.initialState,StackIndexEmbedding.tapesAt
      thinPrepRowsSlots (fun i => (ready.stk i).map id) (fun _ => [])⟩ rowsTime at rows
  simp only [List.map_id,thinPrepMountRows] at rows
  have rowsExact : ThinPrepRun (steinerUnaryThinGraphPreparationStart raw bits n queue suffix) afterRows rowsTime := rows
  let canonicalStart := steinerUnaryThinRawArcRowsStart raw
  let canonicalDone := steinerUnaryThinRawArcRowsHalted raw arcs
  have canonical := StackIndexEmbedding.mountedReturn_run thinPrepCanonSlots thinPrepCanonTag thinPrepCountEntry
    (thinPrepTapes ready.stk [] [] []) (base := ThinPrepCanon.m) (host := thinPrepProgram) (fun _ => rfl)
    (steinerUnaryThinRawArcRowsMachine_run graph)
  have canonicalStartTapes : (fun i => (canonicalStart.stk i).map (Sum.inl : SteinerGraphSeedStartSymbol → ThinPrepSymbol)) =
      ![raw.map Sum.inl,([] : ThinPrepGraph).map Sum.inl,[],[],[],[],[],[],[],[],[]] := by
    funext i
    fin_cases i <;> rfl
  have canonicalDoneTapes : (fun i => (canonicalDone.stk i).map (Sum.inl : SteinerGraphSeedStartSymbol → ThinPrepSymbol)) =
      ![raw.map Sum.inl,arcs.map Sum.inl,[],[],[],[],[],[],[],[],[]] := by
    funext i
    fin_cases i <;> rfl
  change ThinPrepRun ⟨some thinPrepCanonEntry,ThinPrepHost.initialState,StackIndexEmbedding.tapesAt
      thinPrepCanonSlots (fun i => (canonicalStart.stk i).map (Sum.inl : SteinerGraphSeedStartSymbol → ThinPrepSymbol)) (thinPrepTapes ready.stk [] [] [])⟩
    ⟨some thinPrepCountEntry,ThinPrepHost.initialState,StackIndexEmbedding.tapesAt
      thinPrepCanonSlots (fun i => (canonicalDone.stk i).map (Sum.inl : SteinerGraphSeedStartSymbol → ThinPrepSymbol)) (thinPrepTapes ready.stk [] [] [])⟩ graphTime at canonical
  rw [canonicalStartTapes,canonicalDoneTapes] at canonical
  simp only [ready,thinPrepMountCanon] at canonical
  have canonExact : ThinPrepRun afterRows afterGraph graphTime := canonical
  let tally := thinPrepArcTally graph.toFinset.card
  let counterStart := steinerUnaryThinArcRowCountStart arcs
  let counterDone := steinerUnaryThinArcRowCountHalted arcs graph.toFinset.card
  have counted := steinerUnaryThinArcRowCountMachine_run (steinerPresentArcQueries graph.toFinset)
  simp only [steinerPresentArcQueries_length] at counted
  have count := StackIndexEmbedding.mountedReturn_run thinPrepCountSlots thinPrepCountTag .finish
    (thinPrepTapes ready.stk arcs [] []) (base := ThinPrepCount.m) (host := thinPrepProgram) (fun _ => rfl) counted
  have countStartTapes : (fun i => (counterStart.stk i).map (Sum.inl : SteinerGraphSeedStartSymbol → ThinPrepSymbol)) =
      ![arcs.map Sum.inl,([] : ThinPrepGraph).map Sum.inl,([] : ThinPrepGraph).map Sum.inl,[]] := by
    funext i
    fin_cases i <;> rfl
  have countDoneTapes : (fun i => (counterDone.stk i).map (Sum.inl : SteinerGraphSeedStartSymbol → ThinPrepSymbol)) =
      ![arcs.map Sum.inl,arcs.reverse.map Sum.inl,tally.map Sum.inl,[]] := by
    funext i
    fin_cases i <;> rfl
  change ThinPrepRun ⟨some thinPrepCountEntry,ThinPrepHost.initialState,StackIndexEmbedding.tapesAt
      thinPrepCountSlots (fun i => (counterStart.stk i).map (Sum.inl : SteinerGraphSeedStartSymbol → ThinPrepSymbol)) (thinPrepTapes ready.stk arcs [] [])⟩
    ⟨some .finish,ThinPrepHost.initialState,StackIndexEmbedding.tapesAt
      thinPrepCountSlots (fun i => (counterDone.stk i).map (Sum.inl : SteinerGraphSeedStartSymbol → ThinPrepSymbol)) (thinPrepTapes ready.stk arcs [] [])⟩ (2*arcs.length+2) at count
  rw [countStartTapes,countDoneTapes] at count
  simp only [ready,thinPrepMountCount,tally] at count
  have countExact : ThinPrepRun afterGraph afterCount (2*arcs.length+2) := count
  have halt : ThinPrepRun afterCount (steinerUnaryThinGraphPreparationHalted raw bits n history output factor
      arcs graph.toFinset.card) 1 := ⟨⟨1,rfl⟩,le_rfl⟩
  exact thinPrepThen (thinPrepThen (thinPrepThen rowsExact canonExact) countExact) halt

/-- Count work contributes at most cubic growth in the original vertex dimension. -/
noncomputable def steinerUnaryThinGraphPreparationClock : Polynomial ℕ :=
  steinerUnaryThinOrderedFactorClock+steinerUnaryThinRawArcRowsClock+4*Polynomial.X^3+3

theorem steinerUnaryThinGraphPreparationTime_le {n : ℕ} (graph requests : List (Fin n × Fin n))
    (bits : List Bool) (size : ℕ) (nLe : n≤size) (graphLe : graph.length≤size)
    (bitsLe : bits.length≤size) (bytesLe : (steinerUnaryOriginalLateGraph graph).length≤size)
    (countLe : requests.length≤size) :
    let raw := steinerUnaryOriginalLateGraph graph
    let kept := thinStandaloneArrivals graph.toFinset (binaryWordValue bits) requests
    let arcs := encodeSteinerUnaryCutRowStream (steinerPresentArcQueries graph.toFinset)
    let admission := requests.length*steinerUnaryThinChronologicalPerArrival n graph.length bits.length raw.length requests.length+1
    let format := (6*n*kept.reverse.length+3)+(3*(encodeSteinerUnaryCutRowStream kept.reverse).length+1)+1
    let rowsTime := (admission+format+1)+((2*n+7)*bits.length+28*n+31)+1
    let graphTime := (3*raw.length+3)+steinerUnaryCanonicalArcTime raw.length+1
    rowsTime+graphTime+(2*arcs.length+2)+1 ≤ steinerUnaryThinGraphPreparationClock.eval size := by
  intro raw kept arcs admission format rowsTime graphTime
  have rowLe := steinerUnaryThinOrderedFactorTime_le graph requests bits size nLe graphLe bitsLe bytesLe countLe
  have graphBound : graphTime≤steinerUnaryThinRawArcRowsClock.eval size := by
    change (3*raw.length+3)+steinerUnaryCanonicalArcTime raw.length+1≤_
    rw [← steinerUnaryThinRawArcRowsClock_eval raw.length]
    rw [Polynomial.eval_eq_sum_range,Polynomial.eval_eq_sum_range]
    exact Finset.sum_le_sum (fun _ _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left bytesLe _))
  have card : graph.toFinset.card≤n*n := by
    simpa only [Fintype.card_prod,Fintype.card_fin] using (Finset.card_le_univ graph.toFinset)
  have arcBytes : arcs.length≤2*size^3 := by
    change (encodeSteinerUnaryCutRowStream (steinerPresentArcQueries graph.toFinset)).length≤_
    refine (encodeSteinerUnaryCutRowStream_length_le _).trans ?_
    rw [steinerPresentArcQueries_length]
    calc
      2*n*graph.toFinset.card ≤ 2*size*(size*size) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left 2 nLe) (card.trans (Nat.mul_le_mul nLe nLe))
      _ = 2*size^3 := by ring
  simp only [steinerUnaryThinGraphPreparationClock,Polynomial.eval_add,
    Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_X,Polynomial.eval_ofNat]
  change rowsTime≤steinerUnaryThinOrderedFactorClock.eval size at rowLe
  omega

end OnlineReachabilityPreservers
