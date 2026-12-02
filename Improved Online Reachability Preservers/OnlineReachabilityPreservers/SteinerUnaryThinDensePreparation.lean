import OnlineReachabilityPreservers.SteinerUnaryThinDenseInputsMachine
import OnlineReachabilityPreservers.SteinerUnaryThinGraphPreparation

/-! Initialize the service table and dense keys from the live graph counts. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev ThinDensePrepGraph := steinerUnaryThinGraphPreparationMachine
private abbrev ThinDensePrepTables := steinerUnaryThinDenseInputsMachine
private abbrev ThinDensePrepSymbol := SteinerThinAdmissionSymbol
private abbrev ThinDensePrepWord := List ThinDensePrepSymbol
private abbrev ThinDensePrepData := List SteinerGraphSeedStartSymbol
private abbrev ThinDensePrepHistory := List SteinerForestScheduledLegEndpointSymbol
private abbrev ThinDensePrepPorts := Fin 95

private instance : Fintype ThinDensePrepGraph.Λ := ThinDensePrepGraph.ΛFin
private instance : Fintype ThinDensePrepTables.Λ := ThinDensePrepTables.ΛFin
private instance : Fintype ThinDensePrepGraph.σ := ThinDensePrepGraph.σFin
private instance : Fintype ThinDensePrepTables.σ := ThinDensePrepTables.σFin
private instance : Fintype ThinDensePrepSymbol := ThinDensePrepGraph.Γk₀Fin

private inductive ThinDensePrepLabel where
  | graph (phase : ThinDensePrepGraph.Λ)
  | tables (phase : ThinDensePrepTables.Λ)
  | finish
  deriving Fintype

private abbrev ThinDensePrepRegister := ThinDensePrepGraph.σ × ThinDensePrepTables.σ
private abbrev ThinDensePrepProgram :=
  StackMachineTag.Program ThinDensePrepPorts ThinDensePrepSymbol ThinDensePrepLabel ThinDensePrepRegister

private def thinDensePrepGraphSlots : Fin 93 ↪ ThinDensePrepPorts := Fin.castAddEmb 2
private def thinDensePrepTableSlots : Fin 16 ↪ ThinDensePrepPorts :=
  ⟨![0,1,2,93,3,4,5,6,94,7,8,9,10,84,92,11],by decide⟩
private def thinDensePrepTableEntry : ThinDensePrepLabel := .tables ThinDensePrepTables.main

private def thinDensePrepGraphTag :
    StackMachineTag ThinDensePrepSymbol ThinDensePrepSymbol ThinDensePrepGraph.Λ ThinDensePrepLabel
      ThinDensePrepGraph.σ ThinDensePrepRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister := fun state => (state,ThinDensePrepTables.initialState)
  readRegister := Prod.fst
  writeLabel := .graph
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def thinDensePrepTableTag :
    StackMachineTag SteinerGraphSeedStartSymbol ThinDensePrepSymbol ThinDensePrepTables.Λ ThinDensePrepLabel
      ThinDensePrepTables.σ ThinDensePrepRegister where
  writeSymbol := Sum.inl
  readSymbol := Sum.elim some (fun _ => none)
  writeRegister := fun state => (ThinDensePrepGraph.initialState,state)
  readRegister := Prod.snd
  writeLabel := .tables
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def thinDensePrepProgram : ThinDensePrepLabel → ThinDensePrepProgram
  | .graph phase => StackIndexEmbedding.statement thinDensePrepGraphSlots
      (thinDensePrepGraphTag.returningStatement thinDensePrepTableEntry (ThinDensePrepGraph.m phase))
  | .tables phase => StackIndexEmbedding.statement thinDensePrepTableSlots
      (thinDensePrepTableTag.returningStatement .finish (ThinDensePrepTables.m phase))
  | .finish => halt

/-- Use the actual saved vertex tally and the computed distinct-arc tally. -/
abbrev steinerUnaryThinDensePreparationMachine : FinTM2 where
  K := ThinDensePrepPorts
  k₀ := 87
  k₁ := 93
  Γ _ := ThinDensePrepSymbol
  Λ := ThinDensePrepLabel
  σ := ThinDensePrepRegister
  main := .graph ThinDensePrepGraph.main
  initialState := (ThinDensePrepGraph.initialState,ThinDensePrepTables.initialState)
  m := thinDensePrepProgram

private abbrev ThinDensePrepHost := steinerUnaryThinDensePreparationMachine
private abbrev ThinDensePrepRun (first last : ThinDensePrepHost.Cfg) (time : ℕ) :=
  EvalsToInTime ThinDensePrepHost.step first (some last) time

private def thinDensePrepTally (n : ℕ) : ThinDensePrepData := List.replicate n (steinerGraphSeedWordSymbol (some true))
private def thinDensePrepZeroCell (m : ℕ) : ThinDensePrepData :=
  List.replicate (m+1) (steinerGraphSeedWordSymbol (some false))++[steinerGraphSeedWordSymbol none]

private def thinDensePrepTapes (base : Fin 93 → ThinDensePrepWord) (cells keys : ThinDensePrepData) :
    ThinDensePrepPorts → ThinDensePrepWord :=
  Fin.addCases (m := 93) (n := 2) (motive := fun _ => ThinDensePrepWord) base ![cells.map Sum.inl,keys.map Sum.inl]

private def thinDensePrepFinalLow (base : Fin 93 → ThinDensePrepWord) (saved copy : ThinDensePrepData) : Fin 93 → ThinDensePrepWord :=
  Function.update (Function.update base 1 (saved.map Sum.inl)) 5 (copy.map Sum.inl)

private def thinDensePrepCfg (phase : Option ThinDensePrepLabel) (base : Fin 93 → ThinDensePrepWord)
    (cells keys : ThinDensePrepData) : ThinDensePrepHost.Cfg :=
  ⟨phase,ThinDensePrepHost.initialState,thinDensePrepTapes base cells keys⟩

def steinerUnaryThinDensePreparationStart (graph : ThinDensePrepData) (bits : List Bool) (n : ℕ)
    (queue : ThinDensePrepWord) (suffix : ThinDensePrepData) : ThinDensePrepHost.Cfg :=
  thinDensePrepCfg (some ThinDensePrepHost.main) (steinerUnaryThinGraphPreparationStart graph bits n queue suffix).stk [] []

def steinerUnaryThinDensePreparationHalted (graph : ThinDensePrepData) (bits : List Bool) (n : ℕ)
    (history : ThinDensePrepHistory) (output : ThinDensePrepData) (factor : ℕ) (canonical : ThinDensePrepData) (m : ℕ) :
    ThinDensePrepHost.Cfg :=
  let base := (steinerUnaryThinGraphPreparationHalted graph bits n history output factor canonical m).stk
  thinDensePrepCfg none (thinDensePrepFinalLow base (thinDensePrepZeroCell m).reverse (thinDensePrepTally n))
    (steinerUnaryThinZeroTableAnswer (n*n) (m+1)) (encodeSteinerUnaryCutRowStream (steinerAllArcQueries n))

private theorem thinDensePrepMountGraph (base : Fin 93 → ThinDensePrepWord) :
    StackIndexEmbedding.tapesAt thinDensePrepGraphSlots base (fun _ => []) = thinDensePrepTapes base [] [] := by
  funext port
  refine Fin.addCases (m := 93) (n := 2) ?_ ?_ port
  · intro i
    change (StackIndexEmbedding.tapesAt thinDensePrepGraphSlots base _) (thinDensePrepGraphSlots i)=_
    rw [StackIndexEmbedding.tapesAt_image]
    simp only [thinDensePrepTapes,Fin.addCases_left]
  · intro j
    have off (i : Fin 93) : thinDensePrepGraphSlots i ≠ Fin.natAdd 93 j := by
      intro eq
      have place := congrArg Fin.val eq
      change i.val=93+j.val at place
      omega
    rw [StackIndexEmbedding.tapesAt_extra _ _ _ off]
    fin_cases j <;> rfl

private theorem thinDensePrepMountTables (graph : ThinDensePrepData) (bits : List Bool) (n : ℕ)
    (history : ThinDensePrepHistory) (output : ThinDensePrepData) (factor : ℕ) (canonical : ThinDensePrepData) (m : ℕ)
    (saved copy cells keys : ThinDensePrepData) :
    let base := (steinerUnaryThinGraphPreparationHalted graph bits n history output factor canonical m).stk
    let nWord := (thinDensePrepTally n).map Sum.inl
    let mWord := (thinDensePrepTally m).map Sum.inl
    StackIndexEmbedding.tapesAt thinDensePrepTableSlots
      ![[],saved.map Sum.inl,[],cells.map Sum.inl,[],[],copy.map Sum.inl,[],keys.map Sum.inl,[],[],[],[],nWord,mWord,[]]
      (thinDensePrepTapes base [] []) = thinDensePrepTapes (thinDensePrepFinalLow base saved copy) cells keys := by
  intro base nWord mWord
  funext port
  by_cases mounted : ∃ i, thinDensePrepTableSlots i=port
  · obtain ⟨i,rfl⟩ := mounted
    rw [StackIndexEmbedding.tapesAt_image]
    fin_cases i <;> rfl
  · have outside (i : Fin 16) : thinDensePrepTableSlots i≠port := fun eq => mounted ⟨i,eq⟩
    rw [StackIndexEmbedding.tapesAt_extra _ _ _ outside]
    refine Fin.addCases (m := 93) (n := 2) ?_ ?_ port outside
    · intro i off
      have savedOff : i≠1 := fun eq => off 1 (by subst i; rfl)
      have countOff : i≠5 := fun eq => off 6 (by subst i; rfl)
      simp only [thinDensePrepTapes,Fin.addCases_left,thinDensePrepFinalLow,Function.update_of_ne savedOff,
        Function.update_of_ne countOff]
    · intro i off
      fin_cases i
      · exact (off 3 rfl).elim
      · exact (off 8 rfl).elim

private theorem thinDensePrepEmptyLow (graph : ThinDensePrepData) (bits : List Bool) (n : ℕ)
    (history : ThinDensePrepHistory) (output : ThinDensePrepData) (factor : ℕ) (canonical : ThinDensePrepData) (m : ℕ) :
    let base := (steinerUnaryThinGraphPreparationHalted graph bits n history output factor canonical m).stk
    thinDensePrepFinalLow base [] [] = base := by
  intro base
  have saved : base 1=[] := rfl
  have copy : base 5=[] := rfl
  change Function.update (Function.update base 1 []) 5 [] = _
  have sameSaved := Function.update_eq_self (1 : Fin 93) base
  have sameCopy := Function.update_eq_self (5 : Fin 93) base
  rw [saved] at sameSaved
  rw [copy] at sameCopy
  rw [sameSaved,sameCopy]

private def thinDensePrepThen {first middle last : ThinDensePrepHost.Cfg} {m n : ℕ}
    (before : ThinDensePrepRun first middle m) (after : ThinDensePrepRun middle last n) : ThinDensePrepRun first last (m+n) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ before after

/-- The original graph and chronological arrivals now give all dense cells
and keys, with the saved raw inputs and the service data still present. -/
noncomputable def steinerUnaryThinDensePreparationMachine_run {n : ℕ}
    (graph requests : List (Fin n × Fin n)) (bits : List Bool) (suffix : ThinDensePrepData) :
    let raw := steinerUnaryOriginalLateGraph graph
    let kept := thinStandaloneArrivals graph.toFinset (binaryWordValue bits) requests
    let history := kept.reverse.flatMap steinerForestOriginalRoundArrivalWord
    let factor := thinRoundingFactor n (min n (binaryWordValue bits))
    let arcs := encodeSteinerUnaryCutRowStream (steinerPresentArcQueries graph.toFinset)
    let admission := requests.length*steinerUnaryThinChronologicalPerArrival n graph.length bits.length raw.length requests.length+1
    let format := (6*n*kept.reverse.length+3)+(3*(encodeSteinerUnaryCutRowStream kept.reverse).length+1)+1
    let rowsTime := (admission+format+1)+((2*n+7)*bits.length+28*n+31)+1
    let graphTime := (3*raw.length+3)+steinerUnaryCanonicalArcTime raw.length+1
    let elapsed := rowsTime+graphTime+(2*arcs.length+2)+1
    ThinDensePrepRun (steinerUnaryThinDensePreparationStart raw bits n (steinerUnaryThinChronologicalQueue requests) suffix)
      (steinerUnaryThinDensePreparationHalted raw bits n history (encodeSteinerUnaryCutRowStream kept++suffix) factor
        arcs graph.toFinset.card)
      (elapsed+steinerUnaryThinDenseInputsTime n graph.toFinset.card+1) := by
  intro raw kept history factor arcs admission format rowsTime graphTime elapsed
  let queue := steinerUnaryThinChronologicalQueue requests
  let output := encodeSteinerUnaryCutRowStream kept++suffix
  let m := graph.toFinset.card
  let before := steinerUnaryThinGraphPreparationStart raw bits n queue suffix
  let graphReady := steinerUnaryThinGraphPreparationHalted raw bits n history output factor arcs m
  let graphReturn := thinDensePrepCfg (some thinDensePrepTableEntry) graphReady.stk [] []
  let cells := steinerUnaryThinZeroTableAnswer (n*n) (m+1)
  let keys := encodeSteinerUnaryCutRowStream (steinerAllArcQueries n)
  let saved := (thinDensePrepZeroCell m).reverse
  let copy := thinDensePrepTally n
  let tablesReturn := thinDensePrepCfg (some .finish) (thinDensePrepFinalLow graphReady.stk saved copy) cells keys
  have prepared := StackIndexEmbedding.mountedReturn_run thinDensePrepGraphSlots thinDensePrepGraphTag thinDensePrepTableEntry
    (fun _ => []) (base := ThinDensePrepGraph.m) (host := thinDensePrepProgram) (fun _ => rfl)
    (steinerUnaryThinGraphPreparationMachine_run graph requests bits suffix)
  change ThinDensePrepRun ⟨some ThinDensePrepHost.main,ThinDensePrepHost.initialState,StackIndexEmbedding.tapesAt
      thinDensePrepGraphSlots (fun i => (before.stk i).map id) (fun _ => [])⟩
    ⟨some thinDensePrepTableEntry,ThinDensePrepHost.initialState,StackIndexEmbedding.tapesAt
      thinDensePrepGraphSlots (fun i => (graphReady.stk i).map id) (fun _ => [])⟩ elapsed at prepared
  simp only [List.map_id,thinDensePrepMountGraph] at prepared
  have prepareExact : ThinDensePrepRun (steinerUnaryThinDensePreparationStart raw bits n queue suffix) graphReturn elapsed := prepared
  let first := steinerUnaryThinDenseInputsStart n m
  let last := steinerUnaryThinDenseInputsHalted n m
  let tag : SteinerGraphSeedStartSymbol → ThinDensePrepSymbol := Sum.inl
  have initialized := StackIndexEmbedding.mountedReturn_run thinDensePrepTableSlots thinDensePrepTableTag .finish
    (thinDensePrepTapes graphReady.stk [] []) (base := ThinDensePrepTables.m) (host := thinDensePrepProgram) (fun _ => rfl)
    (steinerUnaryThinDenseInputsMachine_run n m)
  have startTapes : (fun i => (first.stk i).map tag) =
      ![[],[].map tag,[],[].map tag,[],[],[].map tag,[],[].map tag,[],[],[],[],copy.map tag,(thinDensePrepTally m).map tag,[]] := by
    funext i
    fin_cases i <;> rfl
  have stopTapes : (fun i => (last.stk i).map tag) =
      ![[],saved.map tag,[],cells.map tag,[],[],copy.map tag,[],keys.map tag,[],[],[],[],copy.map tag,(thinDensePrepTally m).map tag,[]] := by
    have shape : last.stk = _ := steinerUnaryThinDenseInputsHalted_tapes n m
    funext i
    rw [show last.stk i = _ from congrArg (· i) shape]
    fin_cases i <;> rfl
  change ThinDensePrepRun ⟨some thinDensePrepTableEntry,ThinDensePrepHost.initialState,StackIndexEmbedding.tapesAt
      thinDensePrepTableSlots (fun i => (first.stk i).map tag) (thinDensePrepTapes graphReady.stk [] [])⟩
    ⟨some .finish,ThinDensePrepHost.initialState,StackIndexEmbedding.tapesAt
      thinDensePrepTableSlots (fun i => (last.stk i).map tag) (thinDensePrepTapes graphReady.stk [] [])⟩ _ at initialized
  rw [startTapes,stopTapes] at initialized
  simp only [tag,copy,graphReady,thinDensePrepMountTables,thinDensePrepEmptyLow] at initialized
  have initExact : ThinDensePrepRun graphReturn tablesReturn (steinerUnaryThinDenseInputsTime n m) := initialized
  have halt : ThinDensePrepRun tablesReturn (steinerUnaryThinDensePreparationHalted raw bits n history output factor arcs m) 1 :=
    ⟨⟨1,rfl⟩,le_rfl⟩
  exact thinDensePrepThen (thinDensePrepThen prepareExact initExact) halt

/-- A quartic polynomial pays for the dense initialization in an n-vertex graph. -/
noncomputable def steinerUnaryThinDensePreparationClock : Polynomial ℕ :=
  let x := Polynomial.X
  steinerUnaryThinGraphPreparationClock+2*x^4+2*x^3+17*x^2+20*x+26

theorem steinerUnaryThinDensePreparationTime_le {n : ℕ} (graph requests : List (Fin n × Fin n))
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
    let elapsed := rowsTime+graphTime+(2*arcs.length+2)+1
    elapsed+steinerUnaryThinDenseInputsTime n graph.toFinset.card+1≤steinerUnaryThinDensePreparationClock.eval size := by
  intro raw kept arcs admission format rowsTime graphTime elapsed
  let m := graph.toFinset.card
  have prep := steinerUnaryThinGraphPreparationTime_le graph requests bits size nLe graphLe bitsLe bytesLe countLe
  change elapsed≤steinerUnaryThinGraphPreparationClock.eval size at prep
  have card : m≤size^2 := by
    have inside : m≤n^2 := by
      simpa only [Fintype.card_prod,Fintype.card_fin,pow_two] using (Finset.card_le_univ graph.toFinset)
    exact inside.trans (Nat.pow_le_pow_left nLe 2)
  have table : steinerUnaryThinDenseInputsTime n m≤2*size^4+2*size^3+17*size^2+20*size+25 := by
    simp only [steinerUnaryThinDenseInputsTime,steinerUnaryThinDenseZeroTime_eq]
    calc
      _ ≤ size*size*(2*(size^2)+9)+10*size+size^2+15+2*size^3+5*size^2+10*size+2*size^2+10 := by
        gcongr
      _ = _ := by ring
  simp only [steinerUnaryThinDensePreparationClock,Polynomial.eval_add,Polynomial.eval_mul,
    Polynomial.eval_pow,Polynomial.eval_X,Polynomial.eval_ofNat]
  change elapsed+steinerUnaryThinDenseInputsTime n m+1≤_
  omega

end OnlineReachabilityPreservers
