import OnlineReachabilityPreservers.SteinerUnaryThinDensePreparation
import OnlineReachabilityPreservers.SteinerUnaryThinServiceWords

/-! Prepare the deterministic input tapes of the native thin service. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev ThinServicePrepDense := steinerUnaryThinDensePreparationMachine
private abbrev ThinServicePrepWords := steinerUnaryThinServiceWordsMachine
private abbrev ThinServicePrepSymbol := SteinerThinAdmissionSymbol
private abbrev ThinServicePrepWord := List ThinServicePrepSymbol
private abbrev ThinServicePrepGraph := List SteinerGraphSeedStartSymbol
private abbrev ThinServicePrepHistory := List SteinerForestScheduledLegEndpointSymbol
private abbrev ThinServicePrepPorts := Fin 100

private instance : Fintype ThinServicePrepDense.Λ := ThinServicePrepDense.ΛFin
private instance : Fintype ThinServicePrepWords.Λ := ThinServicePrepWords.ΛFin
private instance : Fintype ThinServicePrepDense.σ := ThinServicePrepDense.σFin
private instance : Fintype ThinServicePrepWords.σ := ThinServicePrepWords.σFin
private instance : Fintype ThinServicePrepSymbol := ThinServicePrepDense.Γk₀Fin

private inductive ThinServicePrepLabel where
  | dense (phase : ThinServicePrepDense.Λ)
  | words (phase : ThinServicePrepWords.Λ)
  | finish
  deriving Fintype

private abbrev ThinServicePrepRegister := ThinServicePrepDense.σ × ThinServicePrepWords.σ
private abbrev ThinServicePrepProgram :=
  StackMachineTag.Program ThinServicePrepPorts ThinServicePrepSymbol ThinServicePrepLabel ThinServicePrepRegister

private def thinServicePrepDenseSlots : Fin 95 ↪ ThinServicePrepPorts := Fin.castAddEmb 5
private def thinServicePrepWordSlots : Fin 12 ↪ ThinServicePrepPorts := ⟨![92,89,94,0,2,3,95,96,97,98,93,99],by decide⟩
private def thinServicePrepWordEntry : ThinServicePrepLabel := .words ThinServicePrepWords.main

private def thinServicePrepDenseTag :
    StackMachineTag ThinServicePrepSymbol ThinServicePrepSymbol ThinServicePrepDense.Λ ThinServicePrepLabel
      ThinServicePrepDense.σ ThinServicePrepRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister := fun state => (state,ThinServicePrepWords.initialState)
  readRegister := Prod.fst
  writeLabel := .dense
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def thinServicePrepWordTag :
    StackMachineTag SteinerGraphSeedStartSymbol ThinServicePrepSymbol ThinServicePrepWords.Λ ThinServicePrepLabel
      ThinServicePrepWords.σ ThinServicePrepRegister where
  writeSymbol := Sum.inl
  readSymbol := Sum.elim some (fun _ => none)
  writeRegister := fun state => (ThinServicePrepDense.initialState,state)
  readRegister := Prod.snd
  writeLabel := .words
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def thinServicePrepProgram : ThinServicePrepLabel → ThinServicePrepProgram
  | .dense phase => StackIndexEmbedding.statement thinServicePrepDenseSlots
      (thinServicePrepDenseTag.returningStatement thinServicePrepWordEntry (ThinServicePrepDense.m phase))
  | .words phase => StackIndexEmbedding.statement thinServicePrepWordSlots
      (thinServicePrepWordTag.returningStatement .finish (ThinServicePrepWords.m phase))
  | .finish => halt

/-- Read the live counts and initialized words on their actual tapes. -/
abbrev steinerUnaryThinServicePreparationMachine : FinTM2 where
  K := ThinServicePrepPorts
  k₀ := 87
  k₁ := 99
  Γ _ := ThinServicePrepSymbol
  Λ := ThinServicePrepLabel
  σ := ThinServicePrepRegister
  main := .dense ThinServicePrepDense.main
  initialState := (ThinServicePrepDense.initialState,ThinServicePrepWords.initialState)
  m := thinServicePrepProgram

private abbrev ThinServicePrepHost := steinerUnaryThinServicePreparationMachine
private abbrev ThinServicePrepRun (first last : ThinServicePrepHost.Cfg) (time : ℕ) :=
  EvalsToInTime ThinServicePrepHost.step first (some last) time

private def thinServicePrepBits (bits : List Bool) : ThinServicePrepGraph := bits.map (steinerGraphSeedWordSymbol ∘ some)
private def thinServicePrepTally (m : ℕ) : ThinServicePrepGraph := List.replicate m (steinerGraphSeedWordSymbol (some true))

private def thinServicePrepTapes (base : Fin 95 → ThinServicePrepWord) (extra : Fin 5 → ThinServicePrepGraph) :
    ThinServicePrepPorts → ThinServicePrepWord :=
  Fin.addCases (m := 95) (n := 5) (motive := fun _ => ThinServicePrepWord) base (fun i => (extra i).map Sum.inl)

private def thinServicePrepCfg (phase : Option ThinServicePrepLabel) (base : Fin 95 → ThinServicePrepWord)
    (extra : Fin 5 → ThinServicePrepGraph) : ThinServicePrepHost.Cfg :=
  ⟨phase,ThinServicePrepHost.initialState,thinServicePrepTapes base extra⟩

def steinerUnaryThinServicePreparationStart (graph : ThinServicePrepGraph) (bits : List Bool) (n : ℕ)
    (queue : ThinServicePrepWord) (suffix : ThinServicePrepGraph) : ThinServicePrepHost.Cfg :=
  thinServicePrepCfg (some ThinServicePrepHost.main) (steinerUnaryThinDensePreparationStart graph bits n queue suffix).stk (fun _ => [])

def steinerUnaryThinServicePreparationHalted (graph : ThinServicePrepGraph) (bits : List Bool) (n : ℕ)
    (history : ThinServicePrepHistory) (output : ThinServicePrepGraph) (factor : ℕ) (canonical : ThinServicePrepGraph) (m : ℕ) :
    ThinServicePrepHost.Cfg :=
  let base := (steinerUnaryThinDensePreparationHalted graph bits n history output factor canonical m).stk
  let ceiling := thinServicePrepBits m.bits
  let rounded := thinServicePrepBits factor.bits
  let keys := encodeSteinerUnaryCutRowStream (steinerAllArcQueries n)
  let table := steinerUnaryThinZeroTableAnswer (n*n) (m+1)
  thinServicePrepCfg none base ![ceiling,ceiling.reverse,rounded.reverse,keys.reverse,table.reverse]

private theorem thinServicePrepMountDense (base : Fin 95 → ThinServicePrepWord) :
    StackIndexEmbedding.tapesAt thinServicePrepDenseSlots base (fun _ => []) = thinServicePrepTapes base (fun _ => []) := by
  funext port
  refine Fin.addCases (m := 95) (n := 5) ?_ ?_ port
  · intro i
    change (StackIndexEmbedding.tapesAt thinServicePrepDenseSlots base _) (thinServicePrepDenseSlots i)=_
    rw [StackIndexEmbedding.tapesAt_image]
    simp only [thinServicePrepTapes,Fin.addCases_left]
  · intro j
    have off (i : Fin 95) : thinServicePrepDenseSlots i ≠ Fin.natAdd 95 j := by
      intro eq
      have place := congrArg Fin.val eq
      change i.val=95+j.val at place
      omega
    rw [StackIndexEmbedding.tapesAt_extra _ _ _ off]
    simp only [thinServicePrepTapes,Fin.addCases_right,List.map_nil]

private theorem thinServicePrepMountWords (graph : ThinServicePrepGraph) (bits : List Bool) (n : ℕ)
    (history : ThinServicePrepHistory) (output : ThinServicePrepGraph) (factor : ℕ) (canonical : ThinServicePrepGraph) (m : ℕ)
    (extra : Fin 5 → ThinServicePrepGraph) :
    let base := (steinerUnaryThinDensePreparationHalted graph bits n history output factor canonical m).stk
    let keys := encodeSteinerUnaryCutRowStream (steinerAllArcQueries n)
    let table := steinerUnaryThinZeroTableAnswer (n*n) (m+1)
    let tag : SteinerGraphSeedStartSymbol → ThinServicePrepSymbol := Sum.inl
    StackIndexEmbedding.tapesAt thinServicePrepWordSlots
      ![(thinServicePrepTally m).map tag,(thinServicePrepBits factor.bits).map tag,keys.map tag,[],[],[],
        (extra 0).map tag,(extra 1).map tag,(extra 2).map tag,(extra 3).map tag,table.map tag,(extra 4).map tag]
      (thinServicePrepTapes base (fun _ => [])) = thinServicePrepTapes base extra := by
  intro base keys table tag
  funext port
  by_cases mounted : ∃ i, thinServicePrepWordSlots i=port
  · obtain ⟨i,rfl⟩ := mounted
    rw [StackIndexEmbedding.tapesAt_image]
    fin_cases i <;> try rfl
    change (thinServicePrepBits factor.bits).map tag =
      factor.bits.map (fun b => Sum.inl (steinerGraphSeedWordSymbol (some b)))
    rw [thinServicePrepBits,List.map_map]
    rfl
  · have outside (i : Fin 12) : thinServicePrepWordSlots i≠port := fun eq => mounted ⟨i,eq⟩
    rw [StackIndexEmbedding.tapesAt_extra _ _ _ outside]
    refine Fin.addCases (m := 95) (n := 5) ?_ ?_ port outside
    · intro i _
      simp only [thinServicePrepTapes,Fin.addCases_left]
    · intro i off
      fin_cases i
      · exact (off 6 rfl).elim
      · exact (off 7 rfl).elim
      · exact (off 8 rfl).elim
      · exact (off 9 rfl).elim
      · exact (off 11 rfl).elim

private def thinServicePrepThen {first middle last : ThinServicePrepHost.Cfg} {m n : ℕ}
    (before : ThinServicePrepRun first middle m) (after : ThinServicePrepRun middle last n) : ThinServicePrepRun first last (m+n) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ before after

private noncomputable def thinServicePrepDenseTime {n : ℕ} (graph requests : List (Fin n × Fin n)) (bits : List Bool) : ℕ :=
  let raw := steinerUnaryOriginalLateGraph graph
  let kept := thinStandaloneArrivals graph.toFinset (binaryWordValue bits) requests
  let arcs := encodeSteinerUnaryCutRowStream (steinerPresentArcQueries graph.toFinset)
  let admission := requests.length*steinerUnaryThinChronologicalPerArrival n graph.length bits.length raw.length requests.length+1
  let format := (6*n*kept.reverse.length+3)+(3*(encodeSteinerUnaryCutRowStream kept.reverse).length+1)+1
  let rowsTime := (admission+format+1)+((2*n+7)*bits.length+28*n+31)+1
  let graphTime := (3*raw.length+3)+steinerUnaryCanonicalArcTime raw.length+1
  let elapsed := rowsTime+graphTime+(2*arcs.length+2)+1
  elapsed+steinerUnaryThinDenseInputsTime n graph.toFinset.card+1

private def thinServicePrepWordTime (m factor : ℕ) (keys table : ThinServicePrepGraph) : ℕ :=
  6*m+2*(m.bits.length+factor.bits.length+keys.length+table.length)+12

/-- A transition budget for the entire deterministic preparation. -/
noncomputable def steinerUnaryThinServicePreparationTime {n : ℕ} (graph requests : List (Fin n × Fin n)) (bits : List Bool) : ℕ :=
  let m := graph.toFinset.card
  let factor := thinRoundingFactor n (min n (binaryWordValue bits))
  let keys := encodeSteinerUnaryCutRowStream (steinerAllArcQueries n)
  let table := steinerUnaryThinZeroTableAnswer (n*n) (m+1)
  thinServicePrepDenseTime graph requests bits+thinServicePrepWordTime m factor keys table+1

/-- The raw queue and cutoff yield the chronological rows and all deterministic shared
service fields. The arc samples are a separate input to the subsequent service run. -/
noncomputable def steinerUnaryThinServicePreparationMachine_run {n : ℕ}
    (graph requests : List (Fin n × Fin n)) (bits : List Bool) (suffix : ThinServicePrepGraph) :
    let raw := steinerUnaryOriginalLateGraph graph
    let kept := thinStandaloneArrivals graph.toFinset (binaryWordValue bits) requests
    let history := kept.reverse.flatMap steinerForestOriginalRoundArrivalWord
    let factor := thinRoundingFactor n (min n (binaryWordValue bits))
    let arcs := encodeSteinerUnaryCutRowStream (steinerPresentArcQueries graph.toFinset)
    ThinServicePrepRun (steinerUnaryThinServicePreparationStart raw bits n (steinerUnaryThinChronologicalQueue requests) suffix)
      (steinerUnaryThinServicePreparationHalted raw bits n history (encodeSteinerUnaryCutRowStream kept++suffix) factor
        arcs graph.toFinset.card) (steinerUnaryThinServicePreparationTime graph requests bits) := by
  intro raw kept history factor arcs
  let queue := steinerUnaryThinChronologicalQueue requests
  let output := encodeSteinerUnaryCutRowStream kept++suffix
  let m := graph.toFinset.card
  let first := steinerUnaryThinDensePreparationStart raw bits n queue suffix
  let ready := steinerUnaryThinDensePreparationHalted raw bits n history output factor arcs m
  let afterDense := thinServicePrepCfg (some thinServicePrepWordEntry) ready.stk (fun _ => [])
  let ceiling := thinServicePrepBits m.bits
  let rounded := thinServicePrepBits factor.bits
  let keys := encodeSteinerUnaryCutRowStream (steinerAllArcQueries n)
  let table := steinerUnaryThinZeroTableAnswer (n*n) (m+1)
  let fields : Fin 5 → ThinServicePrepGraph := ![ceiling,ceiling.reverse,rounded.reverse,keys.reverse,table.reverse]
  let afterWords := thinServicePrepCfg (some .finish) ready.stk fields
  have dense := StackIndexEmbedding.mountedReturn_run thinServicePrepDenseSlots thinServicePrepDenseTag thinServicePrepWordEntry
    (fun _ => []) (base := ThinServicePrepDense.m) (host := thinServicePrepProgram) (fun _ => rfl)
    (steinerUnaryThinDensePreparationMachine_run graph requests bits suffix)
  change ThinServicePrepRun ⟨some ThinServicePrepHost.main,ThinServicePrepHost.initialState,StackIndexEmbedding.tapesAt
      thinServicePrepDenseSlots (fun i => (first.stk i).map id) (fun _ => [])⟩
    ⟨some thinServicePrepWordEntry,ThinServicePrepHost.initialState,StackIndexEmbedding.tapesAt
      thinServicePrepDenseSlots (fun i => (ready.stk i).map id) (fun _ => [])⟩ (thinServicePrepDenseTime graph requests bits) at dense
  simp only [List.map_id,thinServicePrepMountDense] at dense
  have denseExact : ThinServicePrepRun (steinerUnaryThinServicePreparationStart raw bits n queue suffix)
      afterDense (thinServicePrepDenseTime graph requests bits) := dense
  let wordsFirst := steinerUnaryThinServiceWordsStart m factor.bits keys table
  let wordsLast := steinerUnaryThinServiceWordsHalted m factor.bits keys table
  let tag : SteinerGraphSeedStartSymbol → ThinServicePrepSymbol := Sum.inl
  have startTapes : (fun i => (wordsFirst.stk i).map tag) =
      ![(thinServicePrepTally m).map tag,rounded.map tag,keys.map tag,[],[],[],
        ([] : ThinServicePrepGraph).map tag,([] : ThinServicePrepGraph).map tag,([] : ThinServicePrepGraph).map tag,
        ([] : ThinServicePrepGraph).map tag,table.map tag,([] : ThinServicePrepGraph).map tag] := by
    funext i
    fin_cases i <;> rfl
  have stopTapes : (fun i => (wordsLast.stk i).map tag) =
      ![(thinServicePrepTally m).map tag,rounded.map tag,keys.map tag,[],[],[],
        (fields 0).map tag,(fields 1).map tag,(fields 2).map tag,(fields 3).map tag,table.map tag,(fields 4).map tag] := by
    funext i
    fin_cases i <;> rfl
  have words := StackIndexEmbedding.mountedReturn_run thinServicePrepWordSlots thinServicePrepWordTag .finish
    (thinServicePrepTapes ready.stk (fun _ => [])) (base := ThinServicePrepWords.m) (host := thinServicePrepProgram) (fun _ => rfl)
    (steinerUnaryThinServiceWordsMachine_run m factor.bits keys table)
  change ThinServicePrepRun ⟨some thinServicePrepWordEntry,ThinServicePrepHost.initialState,StackIndexEmbedding.tapesAt
      thinServicePrepWordSlots (fun i => (wordsFirst.stk i).map tag) (thinServicePrepTapes ready.stk (fun _ => []))⟩
    ⟨some .finish,ThinServicePrepHost.initialState,StackIndexEmbedding.tapesAt thinServicePrepWordSlots
      (fun i => (wordsLast.stk i).map tag) (thinServicePrepTapes ready.stk (fun _ => []))⟩
    (thinServicePrepWordTime m factor keys table) at words
  rw [startTapes,stopTapes] at words
  simp only [tag,rounded,keys,table,ready] at words
  rw [thinServicePrepMountWords raw bits n history output factor arcs m (fun _ => []),
    thinServicePrepMountWords raw bits n history output factor arcs m fields] at words
  have wordsExact : ThinServicePrepRun afterDense afterWords (thinServicePrepWordTime m factor keys table) := words
  have halt : ThinServicePrepRun afterWords
      (steinerUnaryThinServicePreparationHalted raw bits n history output factor arcs m) 1 := ⟨⟨1,rfl⟩,le_rfl⟩
  exact thinServicePrepThen (thinServicePrepThen denseExact wordsExact) halt

theorem steinerUnaryThinZeroTableAnswer_length (count width : ℕ) :
    (steinerUnaryThinZeroTableAnswer count width).length = count*(width+1) := by
  induction count with
  | zero => simp [steinerUnaryThinZeroTableAnswer,encodeSteinerUnaryBitCells]
  | succ count ih =>
    simp only [steinerUnaryThinZeroTableAnswer,List.length_map] at ih ⊢
    rw [List.replicate_succ,encodeSteinerUnaryBitCells_cons]
    simp only [List.length_append,List.length_map,List.length_replicate,List.length_cons,ih,Nat.succ_mul]
    omega

/-- A single polynomial pays for all deterministic preparation from the original fields. -/
noncomputable def steinerUnaryThinServicePreparationClock : Polynomial ℕ :=
  let x := Polynomial.X
  steinerUnaryThinDensePreparationClock+2*x^4+4*x^3+12*x^2+10*x+21

theorem steinerUnaryThinServicePreparationTime_le {n : ℕ} (graph requests : List (Fin n × Fin n))
    (bits : List Bool) (size : ℕ) (nLe : n≤size) (graphLe : graph.length≤size)
    (bitsLe : bits.length≤size) (bytesLe : (steinerUnaryOriginalLateGraph graph).length≤size)
    (countLe : requests.length≤size) :
    steinerUnaryThinServicePreparationTime graph requests bits ≤ steinerUnaryThinServicePreparationClock.eval size := by
  let m := graph.toFinset.card
  let factor := thinRoundingFactor n (min n (binaryWordValue bits))
  let keys := encodeSteinerUnaryCutRowStream (steinerAllArcQueries n)
  let table := steinerUnaryThinZeroTableAnswer (n*n) (m+1)
  have prep := steinerUnaryThinDensePreparationTime_le graph requests bits size nLe graphLe bitsLe bytesLe countLe
  change thinServicePrepDenseTime graph requests bits≤steinerUnaryThinDensePreparationClock.eval size at prep
  have card : m≤size^2 := by
    have orig : m≤n^2 := by
      simpa only [Fintype.card_prod,Fintype.card_fin,pow_two] using (Finset.card_le_univ graph.toFinset)
    exact orig.trans (Nat.pow_le_pow_left nLe 2)
  have bitsOf (t : ℕ) : t.bits.length≤t := by
    rw [Nat.size_eq_bits_len]
    exact Nat.size_le.mpr Nat.lt_two_pow_self
  have ceilingBound : m.bits.length≤size^2 := (bitsOf m).trans card
  have factorBound : factor.bits.length≤5*size+4 := by
    apply (bitsOf factor).trans
    have clipped : min n (binaryWordValue bits)≤n := min_le_left _ _
    have log := Nat.log2_le_self n
    change min n (binaryWordValue bits)+4*(n.log2+1)≤_
    omega
  have keyBound : keys.length≤2*size^3 := by
    refine (encodeSteinerUnaryCutRowStream_length_le _).trans ?_
    rw [steinerAllArcQueries_length]
    calc
      2*n*(n*n) ≤ 2*size*(size*size) := by gcongr
      _ = 2*size^3 := by ring
  have tableBound : table.length≤size^4+2*size^2 := by
    change (steinerUnaryThinZeroTableAnswer (n*n) (m+1)).length≤_
    rw [steinerUnaryThinZeroTableAnswer_length]
    calc
      n*n*(m+1+1) ≤ size*size*(size^2+1+1) := by gcongr
      _ = _ := by ring
  simp only [steinerUnaryThinServicePreparationClock,Polynomial.eval_add,Polynomial.eval_mul,
    Polynomial.eval_pow,Polynomial.eval_X,Polynomial.eval_ofNat]
  change thinServicePrepDenseTime graph requests bits+thinServicePrepWordTime m factor keys table+1≤_
  unfold thinServicePrepWordTime
  omega

end OnlineReachabilityPreservers
