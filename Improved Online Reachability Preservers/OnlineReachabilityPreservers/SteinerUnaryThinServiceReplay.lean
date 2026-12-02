import OnlineReachabilityPreservers.SteinerUnaryCanonicalThinTrace
import OnlineReachabilityPreservers.SteinerUnaryThinQueueTraceMachine
import OnlineReachabilityPreservers.SteinerUnaryThinServicePreparation

/-! Pass the original-input preparation straight to the chronological service worker. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev ThinReplayPrep := steinerUnaryThinServicePreparationMachine
private abbrev ThinReplayWorker := steinerUnaryThinQueueStepMachine
private abbrev ThinReplayGraph := List SteinerGraphSeedStartSymbol
private abbrev ThinReplayAdmission := List SteinerThinAdmissionSymbol
private abbrev ThinReplayHistory := List SteinerForestScheduledLegEndpointSymbol
private abbrev ThinReplayReply := List SteinerThinTraceSymbol
private abbrev ThinReplaySymbol := Unit ⊕ SteinerThinAdmissionSymbol
private abbrev ThinReplayWord := List ThinReplaySymbol
private abbrev ThinReplayPorts := Fin 180

private instance : Fintype ThinReplayPrep.Λ := ThinReplayPrep.ΛFin
private instance : Fintype ThinReplayWorker.Λ := ThinReplayWorker.ΛFin
private instance : Fintype ThinReplayPrep.σ := ThinReplayPrep.σFin
private instance : Fintype ThinReplayWorker.σ := ThinReplayWorker.σFin
private instance : Fintype SteinerThinAdmissionSymbol := ThinReplayPrep.Γk₀Fin

private inductive ThinReplayLabel where
  | prepare (phase : ThinReplayPrep.Λ)
  | serve (phase : ThinReplayWorker.Λ)
  | finish
  deriving Fintype

private abbrev ThinReplayRegister := ThinReplayPrep.σ × ThinReplayWorker.σ
private abbrev ThinReplayProgram :=
  StackMachineTag.Program ThinReplayPorts ThinReplaySymbol ThinReplayLabel ThinReplayRegister

private def thinReplayPrepSlots : Fin 100 ↪ ThinReplayPorts := Fin.castAddEmb 80
private def thinReplayWork (i : Fin 76) : ThinReplayPorts := ⟨101+i.val,by omega⟩
private def thinReplaySharedSlots : Fin 13 ↪ ThinReplayPorts :=
  ⟨![99,177,178,179,84,92,91,98,96,97,100,87,88],by decide⟩

private theorem thinReplayWorkDisjoint (i : Fin 76) (j : Fin 13) : thinReplayWork i ≠ thinReplaySharedSlots j := by
  intro eq
  have loc := congrArg Fin.val eq
  have shared : (thinReplaySharedSlots j).val ≤ 100 ∨ 177 ≤ (thinReplaySharedSlots j).val := by
    fin_cases j <;> decide
  change 101+i.val = (thinReplaySharedSlots j).val at loc
  omega

private def thinReplayServiceSlots : Fin 89 ↪ ThinReplayPorts where
  toFun := Fin.addCases (m := 76) (n := 13) (motive := fun _ => ThinReplayPorts) thinReplayWork thinReplaySharedSlots
  inj' := by
    intro a b
    refine Fin.addCases (m := 76) (n := 13) ?_ ?_ a
    · intro i
      refine Fin.addCases (m := 76) (n := 13) ?_ ?_ b
      · intro j same
        rw [Fin.addCases_left,Fin.addCases_left] at same
        have vals := congrArg Fin.val same
        change 101+i.val=101+j.val at vals
        exact congrArg (Fin.castAdd 13) (Fin.ext (by omega : i.val=j.val))
      · intro j same
        rw [Fin.addCases_left,Fin.addCases_right] at same
        exact (thinReplayWorkDisjoint i j same).elim
    · intro i
      refine Fin.addCases (m := 76) (n := 13) ?_ ?_ b
      · intro j same
        rw [Fin.addCases_right,Fin.addCases_left] at same
        exact (thinReplayWorkDisjoint j i same.symm).elim
      · intro j same
        rw [Fin.addCases_right,Fin.addCases_right] at same
        exact congrArg (Fin.natAdd 76) (thinReplaySharedSlots.injective same)

private theorem thinReplaySlotsWork (i : Fin 76) : thinReplayServiceSlots (Fin.castAdd 13 i)=thinReplayWork i := by
  change Fin.addCases (m := 76) (n := 13) (motive := fun _ => ThinReplayPorts) thinReplayWork thinReplaySharedSlots
    (Fin.castAdd 13 i)=_
  rw [Fin.addCases_left]

private theorem thinReplaySlotsShared (i : Fin 13) : thinReplayServiceSlots (Fin.natAdd 76 i)=thinReplaySharedSlots i := by
  change Fin.addCases (m := 76) (n := 13) (motive := fun _ => ThinReplayPorts) thinReplayWork thinReplaySharedSlots
    (Fin.natAdd 76 i)=_
  rw [Fin.addCases_right]

private def thinReplayGraphSymbol (symbol : SteinerGraphSeedStartSymbol) : ThinReplaySymbol := Sum.inr (Sum.inl symbol)
private def thinReplayTraceSymbol : SteinerThinTraceSymbol → ThinReplaySymbol := Sum.elim Sum.inl thinReplayGraphSymbol
private def thinReplayServeEntry : ThinReplayLabel := .serve ThinReplayWorker.main

private def thinReplayPrepTag :
    StackMachineTag SteinerThinAdmissionSymbol ThinReplaySymbol ThinReplayPrep.Λ ThinReplayLabel
      ThinReplayPrep.σ ThinReplayRegister where
  writeSymbol := Sum.inr
  readSymbol := Sum.elim (fun _ => none) some
  writeRegister := fun state => (state,ThinReplayWorker.initialState)
  readRegister := Prod.fst
  writeLabel := .prepare
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def thinReplayServiceTag :
    StackMachineTag SteinerThinTraceSymbol ThinReplaySymbol ThinReplayWorker.Λ ThinReplayLabel
      ThinReplayWorker.σ ThinReplayRegister where
  writeSymbol := thinReplayTraceSymbol
  readSymbol
    | .inl token => some (Sum.inl token)
    | .inr (.inl symbol) => some (Sum.inr symbol)
    | .inr (.inr _) => none
  writeRegister := fun state => (ThinReplayPrep.initialState,state)
  readRegister := Prod.snd
  writeLabel := .serve
  read_written_symbol symbol := by cases symbol <;> rfl
  read_written_register _ := rfl

private def thinReplayProgram : ThinReplayLabel → ThinReplayProgram
  | .prepare phase => StackIndexEmbedding.statement thinReplayPrepSlots
      (thinReplayPrepTag.returningStatement thinReplayServeEntry (ThinReplayPrep.m phase))
  | .serve phase => StackIndexEmbedding.statement thinReplayServiceSlots
      (thinReplayServiceTag.returningStatement .finish (ThinReplayWorker.m phase))
  | .finish => halt

/-- The chronological service worker reads the live deterministic fields
and the supplied threshold stream, with a separate bank for its work tapes. -/
abbrev steinerUnaryThinServiceReplayMachine : FinTM2 where
  K := ThinReplayPorts
  k₀ := 87
  k₁ := 177
  Γ _ := ThinReplaySymbol
  Λ := ThinReplayLabel
  σ := ThinReplayRegister
  main := .prepare ThinReplayPrep.main
  initialState := (ThinReplayPrep.initialState,ThinReplayWorker.initialState)
  m := thinReplayProgram

private abbrev ThinReplayHost := steinerUnaryThinServiceReplayMachine
private abbrev ThinReplayRun (first last : ThinReplayHost.Cfg) (time : ℕ) :=
  EvalsToInTime ThinReplayHost.step first (some last) time
private abbrev ThinReplayTapes := ThinReplayPorts → ThinReplayWord

private def thinReplayFresh (samples : ThinReplayGraph) (port : Fin 80) : ThinReplayWord :=
  if port=0 then samples.reverse.map thinReplayGraphSymbol else []

private def thinReplayTapes (base : Fin 100 → ThinReplayAdmission) (samples : ThinReplayGraph) : ThinReplayTapes :=
  Fin.addCases (m := 100) (n := 80) (motive := fun _ => ThinReplayWord) (fun i => (base i).map Sum.inr) (thinReplayFresh samples)

private def thinReplayUpdated (base : ThinReplayTapes) (queue table records : ThinReplayReply) : ThinReplayTapes :=
  Function.update (Function.update (Function.update base 88 (queue.map thinReplayTraceSymbol)) 99
    (table.map thinReplayTraceSymbol)) 177 (records.map thinReplayTraceSymbol)

private def thinReplayCfg (phase : Option ThinReplayLabel) (tapes : ThinReplayTapes) : ThinReplayHost.Cfg :=
  ⟨phase,ThinReplayHost.initialState,tapes⟩

def steinerUnaryThinServiceReplayStart (graph : ThinReplayGraph) (bits : List Bool) (n : ℕ)
    (queue : ThinReplayAdmission) (samples : ThinReplayGraph) : ThinReplayHost.Cfg :=
  thinReplayCfg (some ThinReplayHost.main) (thinReplayTapes (steinerUnaryThinServicePreparationStart graph bits n queue []).stk samples)

def steinerUnaryThinServiceReplayHalted (graph : ThinReplayGraph) (bits : List Bool) (n : ℕ)
    (history : ThinReplayHistory) (output : ThinReplayGraph) (factor : ℕ) (canonical : ThinReplayGraph) (m : ℕ)
    (samples : ThinReplayGraph) (table records : ThinReplayReply) : ThinReplayHost.Cfg :=
  let low := (steinerUnaryThinServicePreparationHalted graph bits n history output factor canonical m).stk
  thinReplayCfg none (thinReplayUpdated (thinReplayTapes low samples) [] table records)

/-- Shared service fields at the selected factor, with blank endpoint buffers. -/
def steinerUnaryThinServiceSharedFields {n : ℕ} (G : Arcs (Fin n)) (factor : ℕ) (samples : List (BinaryThinThresholdRow n)) :
    SteinerThinTraceField → ThinReplayGraph
  | .source | .target => []
  | .dimension => List.replicate n (steinerGraphSeedWordSymbol (some true))
  | .supply => List.replicate G.card (steinerGraphSeedWordSymbol (some true))
  | .arcs => encodeSteinerUnaryCutRowStream (steinerPresentArcQueries G)
  | .tableKeys => encodeSteinerUnaryCutRowStream (steinerAllArcQueries n)
  | .ceiling => G.card.bits.map (steinerGraphSeedWordSymbol ∘ some)
  | .factor => factor.bits.map (steinerGraphSeedWordSymbol ∘ some)
  | .samples => encodeSteinerUnaryThinRoundingSampleStream samples

private theorem thinReplayFields_agree {n : ℕ} (G : Arcs (Fin n)) (factor : ℕ) (samples : List (BinaryThinThresholdRow n))
    (demand : Fin n × Fin n) :
    steinerThinTraceFieldsWithoutEndpoints (steinerThinTraceFieldWords (steinerPresentArcQueries G) (steinerAllArcQueries n)
      G.card.bits factor.bits samples demand G.card) =
    steinerThinTraceFieldsWithoutEndpoints (steinerUnaryThinServiceSharedFields G factor samples) := by
  funext field
  cases field <;> rfl

private theorem thinReplayMountPrep (base : Fin 100 → ThinReplayAdmission) (samples : ThinReplayGraph) :
    StackIndexEmbedding.tapesAt thinReplayPrepSlots (fun i => (base i).map Sum.inr)
      (thinReplayTapes (fun _ => []) samples) = thinReplayTapes base samples := by
  funext port
  refine Fin.addCases (m := 100) (n := 80) ?_ ?_ port
  · intro j
    change (StackIndexEmbedding.tapesAt thinReplayPrepSlots _ _) (thinReplayPrepSlots j)=_
    rw [StackIndexEmbedding.tapesAt_image]
    simp only [thinReplayTapes,Fin.addCases_left]
  · intro j
    have off (i : Fin 100) : thinReplayPrepSlots i ≠ Fin.natAdd 100 j := by
      intro eq
      have place := congrArg Fin.val eq
      change i.val=100+j.val at place
      omega
    rw [StackIndexEmbedding.tapesAt_extra _ _ _ off]
    simp only [thinReplayTapes,Fin.addCases_right]

private theorem thinReplayWorkWord (shared : SteinerThinTraceField → ThinReplayGraph)
    (queue table records : ThinReplayReply) (i : Fin 76) :
    (steinerUnaryThinQueueStepReady shared queue table records).stk (Fin.castAdd 13 i) = [] := by
  rw [steinerUnaryThinQueueStepReady_tapes]
  have outer : Fin.castAdd 13 i = Fin.castAdd 1 (Fin.castAdd 10 (Fin.castAdd 2 i)) := rfl
  rw [outer]
  simp only [Fin.addCases_left]
  have awayTable : (Fin.castAdd 2 i : Fin 78)≠76 := by
    intro eq
    have h := congrArg Fin.val eq
    change i.val=76 at h
    omega
  have awayRecords : (Fin.castAdd 2 i : Fin 78)≠77 := by
    intro eq
    have h := congrArg Fin.val eq
    change i.val=77 at h
    omega
  simp only [awayTable,awayRecords,ite_false]

private theorem thinReplayHighWords (shared : SteinerThinTraceField → ThinReplayGraph)
    (queue table records : ThinReplayReply) :
    (fun i : Fin 13 => (steinerUnaryThinQueueStepReady shared queue table records).stk (Fin.natAdd 76 i)) =
      ![table,records,[],[],(shared .dimension).reverse.map Sum.inr,(shared .supply).reverse.map Sum.inr,
        (shared .arcs).reverse.map Sum.inr,(shared .tableKeys).reverse.map Sum.inr,(shared .ceiling).reverse.map Sum.inr,
        (shared .factor).reverse.map Sum.inr,(shared .samples).reverse.map Sum.inr,[],queue] := by
  rw [steinerUnaryThinQueueStepReady_tapes]
  funext i
  fin_cases i <;> rfl

private theorem thinReplayMountService {n : ℕ} (graph : List (Fin n × Fin n)) (bits : List Bool)
    (history : ThinReplayHistory) (output : ThinReplayGraph) (factor : ℕ) (samples : List (BinaryThinThresholdRow n))
    (queue table records : ThinReplayReply) :
    let G := graph.toFinset
    let shared := steinerUnaryThinServiceSharedFields G factor samples
    let arcWord := encodeSteinerUnaryCutRowStream (steinerPresentArcQueries G)
    let low := (steinerUnaryThinServicePreparationHalted (steinerUnaryOriginalLateGraph graph) bits n history output factor arcWord G.card).stk
    let before := thinReplayTapes low (shared .samples)
    StackIndexEmbedding.tapesAt thinReplayServiceSlots
      (fun i => ((steinerUnaryThinQueueStepReady shared queue table records).stk i).map thinReplayTraceSymbol) before =
      thinReplayUpdated before queue table records := by
  intro G shared arcWord low before
  have passive (port : ThinReplayPorts) (offQueue : port≠88) (offTable : port≠99) (offRecords : port≠177) :
      thinReplayUpdated before queue table records port = before port := by
    simp only [thinReplayUpdated,Function.update_of_ne offQueue,Function.update_of_ne offTable,Function.update_of_ne offRecords]
  have data (word : ThinReplayGraph) (port : ThinReplayPorts) (offQueue : port≠88) (offTable : port≠99) (offRecords : port≠177)
      (present : before port=(word.map Sum.inl).map Sum.inr) :
      (word.map Sum.inr).map thinReplayTraceSymbol = thinReplayUpdated before queue table records port := by
    rw [passive port offQueue offTable offRecords,present]
    simp only [List.map_map]
    rfl
  funext port
  by_cases mounted : ∃ i, thinReplayServiceSlots i=port
  · obtain ⟨i,rfl⟩ := mounted
    rw [StackIndexEmbedding.tapesAt_image]
    refine Fin.addCases (m := 76) (n := 13) ?_ ?_ i
    · intro j
      rw [thinReplayWorkWord,List.map_nil,thinReplaySlotsWork]
      have apart88 : thinReplayWork j≠88 := thinReplayWorkDisjoint j 12
      have apart99 : thinReplayWork j≠99 := thinReplayWorkDisjoint j 0
      have apart177 : thinReplayWork j≠177 := thinReplayWorkDisjoint j 1
      rw [thinReplayUpdated,Function.update_of_ne apart177,Function.update_of_ne apart99,Function.update_of_ne apart88]
      have high : thinReplayWork j = Fin.natAdd 100 (⟨1+j.val,by omega⟩ : Fin 80) := by
        apply Fin.ext
        change 101+j.val=100+(1+j.val)
        omega
      rw [high]
      simp only [before,thinReplayTapes,Fin.addCases_right,thinReplayFresh]
      have off : (⟨1+j.val,by omega⟩ : Fin 80) ≠ 0 := by
        intro eq
        have pos := congrArg Fin.val eq
        change 1+j.val=0 at pos
        omega
      rw [ite_eq_right off]
    · intro j
      rw [thinReplaySlotsShared]
      have shape := congrArg (· j) (thinReplayHighWords shared queue table records)
      change (steinerUnaryThinQueueStepReady shared queue table records).stk (Fin.natAdd 76 j) = _ at shape
      change ((steinerUnaryThinQueueStepReady shared queue table records).stk (Fin.natAdd 76 j)).map thinReplayTraceSymbol =
        thinReplayUpdated before queue table records (thinReplaySharedSlots j)
      rw [shape]
      fin_cases j
      · rfl
      · rfl
      · rfl
      · rfl
      · change ((List.replicate n (steinerGraphSeedWordSymbol (some true))).reverse.map Sum.inr).map thinReplayTraceSymbol =
          thinReplayUpdated before queue table records 84
        rw [List.reverse_replicate]
        exact data _ _ (by decide) (by decide) (by decide) rfl
      · change ((List.replicate G.card (steinerGraphSeedWordSymbol (some true))).reverse.map Sum.inr).map thinReplayTraceSymbol =
          thinReplayUpdated before queue table records 92
        rw [List.reverse_replicate]
        exact data _ _ (by decide) (by decide) (by decide) rfl
      · change (arcWord.reverse.map Sum.inr).map thinReplayTraceSymbol = thinReplayUpdated before queue table records 91
        exact data _ _ (by decide) (by decide) (by decide) rfl
      · change ((encodeSteinerUnaryCutRowStream (steinerAllArcQueries n)).reverse.map Sum.inr).map thinReplayTraceSymbol =
          thinReplayUpdated before queue table records 98
        exact data _ _ (by decide) (by decide) (by decide) rfl
      · change ((G.card.bits.map (steinerGraphSeedWordSymbol ∘ some)).reverse.map Sum.inr).map thinReplayTraceSymbol =
          thinReplayUpdated before queue table records 96
        exact data _ _ (by decide) (by decide) (by decide) rfl
      · change ((factor.bits.map (steinerGraphSeedWordSymbol ∘ some)).reverse.map Sum.inr).map thinReplayTraceSymbol =
          thinReplayUpdated before queue table records 97
        exact data _ _ (by decide) (by decide) (by decide) rfl
      · change ((shared .samples).reverse.map Sum.inr).map thinReplayTraceSymbol = thinReplayUpdated before queue table records 100
        apply data _ _ (by decide) (by decide) (by decide)
        change (shared .samples).reverse.map thinReplayGraphSymbol = (((shared .samples).reverse.map Sum.inl).map Sum.inr)
        rw [List.map_map]
        rfl
      · change [] = thinReplayUpdated before queue table records 87
        rw [passive 87 (by decide) (by decide) (by decide)]
        rfl
      · rfl
  · have off (i : Fin 89) : thinReplayServiceSlots i≠port := fun eq => mounted ⟨i,eq⟩
    rw [StackIndexEmbedding.tapesAt_extra _ _ _ off]
    have queueOff : port≠88 := fun eq => off 88 (by subst port; rfl)
    have tableOff : port≠99 := fun eq => off 76 (by subst port; rfl)
    have recordsOff : port≠177 := fun eq => off 77 (by subst port; rfl)
    simp only [thinReplayUpdated,Function.update_of_ne queueOff,Function.update_of_ne tableOff,Function.update_of_ne recordsOff]

private def thinReplayThen {first middle last : ThinReplayHost.Cfg} {m n : ℕ}
    (before : ThinReplayRun first middle m) (after : ThinReplayRun middle last n) : ThinReplayRun first last (m+n) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ before after

/-- Process the raw arrivals, then invoke the native queue worker on the live
service frame. The threshold word is supplied as typed sample rows. -/
noncomputable def steinerUnaryThinServiceReplayMachine_run {n : ℕ} (graph requests : List (Fin n × Fin n))
    (bits : List Bool) (samples : List (BinaryThinThresholdRow n)) :
    let G := graph.toFinset
    let raw := steinerUnaryOriginalLateGraph graph
    let kept := thinStandaloneArrivals G (binaryWordValue bits) requests
    let history := kept.reverse.flatMap steinerForestOriginalRoundArrivalWord
    let factor := thinRoundingFactor n (min n (binaryWordValue bits))
    let arcs := steinerPresentArcQueries G
    let keys := steinerAllArcQueries n
    let cells := steinerUnaryCanonicalThinCells n G.card
    let sampleWord := encodeSteinerUnaryThinRoundingSampleStream samples
    let result := steinerThinNativeTraceFrom arcs keys G.card.bits factor.bits samples G.card kept cells
    let size := n+(encodeSteinerUnaryThinTrace arcs keys cells G.card.bits factor.bits samples kept G.card).length
    ThinReplayRun (steinerUnaryThinServiceReplayStart raw bits n (steinerUnaryThinChronologicalQueue requests) sampleWord)
      (steinerUnaryThinServiceReplayHalted raw bits n history (encodeSteinerUnaryCutRowStream kept) factor
        (encodeSteinerUnaryCutRowStream arcs) G.card sampleWord (steinerUnaryThinLiveTable result.2).reverse result.1.reverse)
      (steinerUnaryThinServicePreparationTime graph requests bits+steinerUnaryThinQueueTraceClock.eval size+1) := by
  intro G raw kept history factor arcs keys cells sampleWord result size
  let queue := steinerUnaryThinChronologicalQueue requests
  let output := encodeSteinerUnaryCutRowStream kept
  let arcWord := encodeSteinerUnaryCutRowStream arcs
  let first := steinerUnaryThinServicePreparationStart raw bits n queue []
  let prepared := steinerUnaryThinServicePreparationHalted raw bits n history output factor arcWord G.card
  let base := thinReplayTapes prepared.stk sampleWord
  let afterPrep := thinReplayCfg (some thinReplayServeEntry) base
  let shared := steinerUnaryThinServiceSharedFields G factor samples
  let readyQueue := encodeSteinerUnaryThinQueue kept
  let readyTable := (steinerUnaryThinLiveTable cells).reverse
  let lastTable := (steinerUnaryThinLiveTable result.2).reverse
  let records := result.1.reverse
  let finished := thinReplayCfg (some .finish) (thinReplayUpdated base [] lastTable records)
  have prepare := steinerUnaryThinServicePreparationMachine_run graph requests bits []
  simp only [List.append_nil] at prepare
  have startup := StackIndexEmbedding.mountedReturn_run thinReplayPrepSlots thinReplayPrepTag thinReplayServeEntry
    (thinReplayTapes (fun _ => []) sampleWord) (base := ThinReplayPrep.m) (host := thinReplayProgram) (fun _ => rfl) prepare
  change ThinReplayRun
    ⟨some ThinReplayHost.main,ThinReplayHost.initialState,StackIndexEmbedding.tapesAt thinReplayPrepSlots
      (fun i => (first.stk i).map Sum.inr) (thinReplayTapes (fun _ => []) sampleWord)⟩
    ⟨some thinReplayServeEntry,ThinReplayHost.initialState,StackIndexEmbedding.tapesAt thinReplayPrepSlots
      (fun i => (prepared.stk i).map Sum.inr) (thinReplayTapes (fun _ => []) sampleWord)⟩ _ at startup
  simp only [thinReplayMountPrep] at startup
  have startupExact : ThinReplayRun (steinerUnaryThinServiceReplayStart raw bits n queue sampleWord)
      afterPrep (steinerUnaryThinServicePreparationTime graph requests bits) := startup
  have serve := steinerUnaryThinQueueStepMachine_trace arcs keys cells G.card.bits factor.bits samples kept G.card shared []
    (fun d _ => thinReplayFields_agree G factor samples d)
  simp only [List.append_nil] at serve
  have served := StackIndexEmbedding.mountedReturn_run thinReplayServiceSlots thinReplayServiceTag .finish
    base (base := ThinReplayWorker.m) (host := thinReplayProgram) (fun _ => rfl) serve
  change ThinReplayRun ⟨some thinReplayServeEntry,ThinReplayHost.initialState,StackIndexEmbedding.tapesAt
      thinReplayServiceSlots (fun i => ((steinerUnaryThinQueueStepReady shared readyQueue readyTable []).stk i).map
        thinReplayTraceSymbol) base⟩
    ⟨some .finish,ThinReplayHost.initialState,StackIndexEmbedding.tapesAt thinReplayServiceSlots
      (fun i => ((steinerUnaryThinQueueStepReady shared [] lastTable records).stk i).map thinReplayTraceSymbol) base⟩
    (steinerUnaryThinQueueTraceClock.eval size) at served
  have initialMount := thinReplayMountService graph bits history output factor samples readyQueue readyTable []
  have finalMount := thinReplayMountService graph bits history output factor samples [] lastTable records
  change StackIndexEmbedding.tapesAt thinReplayServiceSlots
    (fun i => ((steinerUnaryThinQueueStepReady shared readyQueue readyTable []).stk i).map thinReplayTraceSymbol) base =
    thinReplayUpdated base readyQueue readyTable [] at initialMount
  change StackIndexEmbedding.tapesAt thinReplayServiceSlots
    (fun i => ((steinerUnaryThinQueueStepReady shared [] lastTable records).stk i).map thinReplayTraceSymbol) base =
    thinReplayUpdated base [] lastTable records at finalMount
  rw [initialMount,finalMount] at served
  have queueExact : base 88 = readyQueue.map thinReplayTraceSymbol := by
    change (output.map Sum.inl).map Sum.inr = (output.map Sum.inr).map thinReplayTraceSymbol
    simp only [List.map_map]
    rfl
  have tableExact : base 99 = readyTable.map thinReplayTraceSymbol := by
    change (((steinerUnaryThinZeroTableAnswer (n*n) (G.card+1)).reverse.map Sum.inl).map Sum.inr) =
      (steinerUnaryThinLiveTable cells).reverse.map thinReplayTraceSymbol
    simp only [steinerUnaryThinZeroTableAnswer,steinerUnaryThinLiveTable,steinerUnaryCanonicalThinCells,cells,
      List.map_reverse,List.map_map]
    rfl
  have noRecords : base 177=[] := rfl
  have sameQueue := Function.update_eq_self (88 : ThinReplayPorts) base
  have sameTable := Function.update_eq_self (99 : ThinReplayPorts) base
  have sameRecords := Function.update_eq_self (177 : ThinReplayPorts) base
  rw [queueExact] at sameQueue
  rw [tableExact] at sameTable
  rw [noRecords] at sameRecords
  have initial : thinReplayUpdated base readyQueue readyTable []=base := by
    simp only [thinReplayUpdated,List.map_nil,sameQueue,sameTable,sameRecords]
  rw [initial] at served
  have servedExact : ThinReplayRun afterPrep finished (steinerUnaryThinQueueTraceClock.eval size) := served
  have halt : ThinReplayRun finished (steinerUnaryThinServiceReplayHalted raw bits n history output factor arcWord G.card
    sampleWord lastTable records) 1 := ⟨⟨1,rfl⟩,le_rfl⟩
  exact thinReplayThen (thinReplayThen startupExact servedExact) halt


/-- At replay entry, the prepared sample archive occupies only its own tape. -/
theorem steinerUnaryThinServiceReplayStart_samples_tapes (graph : ThinReplayGraph) (bits : List Bool) (n : ℕ)
    (queue : ThinReplayAdmission) (samples : ThinReplayGraph) :
    (steinerUnaryThinServiceReplayStart graph bits n queue samples).stk =
      Function.update (steinerUnaryThinServiceReplayStart graph bits n queue []).stk 100
        (samples.reverse.map fun word => Sum.inr (Sum.inl word)) := by
  unfold steinerUnaryThinServiceReplayStart thinReplayCfg
  funext port
  by_cases sampleSlot : port=100
  · subst port
    rw [Function.update_self]
    rfl
  · rw [Function.update_of_ne sampleSlot]
    refine Fin.addCases (m := 100) (n := 80) ?_ ?_ port sampleSlot
    · intro i _
      simp only [thinReplayTapes,Fin.addCases_left]
    · intro j different
      have nonzero : j≠0 := fun same => different (by subst j; rfl)
      simp only [thinReplayTapes,Fin.addCases_right,thinReplayFresh,nonzero,ite_false]

/-- At replay entry, port 82 contains the saved original graph. -/
theorem steinerUnaryThinServiceReplayStart_graph_tape (graph : ThinReplayGraph) (bits : List Bool) (n : ℕ)
    (queue : ThinReplayAdmission) (samples : ThinReplayGraph) :
    (steinerUnaryThinServiceReplayStart graph bits n queue samples).stk 82 =
      graph.map (fun word => Sum.inr (Sum.inl word)) := by
  change ((graph.map (Sum.inl : SteinerGraphSeedStartSymbol → SteinerThinAdmissionSymbol)).map
    (Sum.inr : SteinerThinAdmissionSymbol → ThinReplaySymbol)) = _
  rw [List.map_map]
  rfl

end OnlineReachabilityPreservers
