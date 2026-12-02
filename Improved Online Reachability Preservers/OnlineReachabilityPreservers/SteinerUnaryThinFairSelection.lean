import OnlineReachabilityPreservers.SteinerUnaryThinCanonicalSeedPackets
import OnlineReachabilityPreservers.SteinerUnaryThinServiceOriginalGraphs

/-! Prepare fair samples and select the thin preserver on one physical machine. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev ThinFairSelectSeed := steinerUnaryThinCanonicalSeedPacketsMachine
private abbrev ThinFairSelectSolve := steinerUnaryThinServiceSelectionMachine
private abbrev ThinFairSelectPort := Fin 214
private abbrev ThinFairSelectGraph := List SteinerGraphSeedStartSymbol
private abbrev ThinFairSelectArcSymbol := Unit ⊕ SteinerThinAdmissionSymbol

/-- The original selector alphabet, with a separate tag for the seed separator. -/
abbrev SteinerThinFairSelectionSymbol := ThinFairSelectArcSymbol ⊕ Bool

private abbrev ThinFairSelectWord := List SteinerThinFairSelectionSymbol
private abbrev ThinFairSelectSeedWord := List SteinerThinSeedPacketSymbol
private abbrev ThinFairSelectArcWord := List ThinFairSelectArcSymbol

private instance : Fintype ThinFairSelectSeed.Λ := ThinFairSelectSeed.ΛFin
private instance : Fintype ThinFairSelectSeed.σ := ThinFairSelectSeed.σFin
private instance : Fintype ThinFairSelectSolve.Λ := ThinFairSelectSolve.ΛFin
private instance : Fintype ThinFairSelectSolve.σ := ThinFairSelectSolve.σFin

private inductive ThinFairSelectLabel where
  | seed (state : ThinFairSelectSeed.Λ)
  | inspect
  | select (state : ThinFairSelectSolve.Λ)
  | finish
  deriving Fintype

private abbrev ThinFairSelectRegister :=
  ThinFairSelectSeed.σ × ThinFairSelectSolve.σ × Option SteinerThinFairSelectionSymbol

private abbrev ThinFairSelectProgram := StackMachineTag.Program ThinFairSelectPort
  SteinerThinFairSelectionSymbol ThinFairSelectLabel ThinFairSelectRegister

private def thinFairSelectInitial : ThinFairSelectRegister :=
  (ThinFairSelectSeed.initialState,ThinFairSelectSolve.initialState,none)

private def thinFairSelectSeedSlots : Fin 28 ↪ ThinFairSelectPort :=
  ⟨![186,187,188,189,190,191,192,193,194,195,196,197,198,199,200,201,202,203,
     204,205,206,207,208,209,210,100,212,82],by decide⟩

private def thinFairSelectSolveSlots : Fin 186 ↪ ThinFairSelectPort := Fin.castAddEmb 28
private def thinFairSelectEntry : ThinFairSelectLabel := .select ThinFairSelectSolve.main

private def thinFairSelectGraphSymbol (word : SteinerGraphSeedStartSymbol) : ThinFairSelectArcSymbol :=
  Sum.inr (Sum.inl word)

private def thinFairSelectSeedSymbol : SteinerThinSeedPacketSymbol → SteinerThinFairSelectionSymbol
  | Sum.inl word => Sum.inl (thinFairSelectGraphSymbol word)
  | Sum.inr tag => Sum.inr tag

private def thinFairSelectReadSeed : SteinerThinFairSelectionSymbol → Option SteinerThinSeedPacketSymbol
  | Sum.inl (Sum.inr (Sum.inl word)) => some (Sum.inl word)
  | Sum.inr tag => some (Sum.inr tag)
  | _ => none

private def thinFairSelectSeedTag :
    StackMachineTag SteinerThinSeedPacketSymbol SteinerThinFairSelectionSymbol ThinFairSelectSeed.Λ
      ThinFairSelectLabel ThinFairSelectSeed.σ ThinFairSelectRegister where
  writeSymbol := thinFairSelectSeedSymbol
  readSymbol := thinFairSelectReadSeed
  writeRegister := fun state => (state,ThinFairSelectSolve.initialState,none)
  readRegister := Prod.fst
  writeLabel := .seed
  read_written_symbol word := by cases word <;> rfl
  read_written_register _ := rfl

private def thinFairSelectSolveTag :
    StackMachineTag ThinFairSelectArcSymbol SteinerThinFairSelectionSymbol ThinFairSelectSolve.Λ
      ThinFairSelectLabel ThinFairSelectSolve.σ ThinFairSelectRegister where
  writeSymbol := Sum.inl
  readSymbol := Sum.elim some (fun _ => none)
  writeRegister := fun state => (ThinFairSelectSeed.initialState,state,none)
  readRegister := fun state => state.2.1
  writeLabel := .select
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def thinFairSelectProgram : ThinFairSelectLabel → ThinFairSelectProgram
  | .seed state => StackIndexEmbedding.statement thinFairSelectSeedSlots
      (thinFairSelectSeedTag.returningStatement .inspect (ThinFairSelectSeed.m state))
  | .inspect => peek 202 (fun _ word => (ThinFairSelectSeed.initialState,ThinFairSelectSolve.initialState,word)) <|
      branch (fun state => state.2.2.isSome)
        (load (fun _ => thinFairSelectInitial) (goto (fun _ => thinFairSelectEntry)))
        (load (fun _ => thinFairSelectInitial) halt)
  | .select state => StackIndexEmbedding.statement thinFairSelectSolveSlots
      (thinFairSelectSolveTag.returningStatement .finish (ThinFairSelectSolve.m state))
  | .finish => halt

/-- At the handoff the original graph and the finished sample archive already occupy the selector's tapes. -/
abbrev steinerUnaryThinFairSelectionMachine : FinTM2 where
  K := ThinFairSelectPort
  k₀ := 87
  k₁ := 182
  Γ _ := SteinerThinFairSelectionSymbol
  Λ := ThinFairSelectLabel
  σ := ThinFairSelectRegister
  main := .seed ThinFairSelectSeed.main
  initialState := thinFairSelectInitial
  m := thinFairSelectProgram

private abbrev ThinFairSelectHost := steinerUnaryThinFairSelectionMachine
private abbrev ThinFairSelectRun (first last : ThinFairSelectHost.Cfg) (time : ℕ) :=
  EvalsToInTime ThinFairSelectHost.step first (some last) time

private def thinFairSelectTapes (solve : Fin 186 → ThinFairSelectArcWord) (seed : Fin 28 → ThinFairSelectSeedWord)
    (port : ThinFairSelectPort) : ThinFairSelectWord :=
  Fin.addCases (m := 186) (n := 28) (motive := fun _ => ThinFairSelectWord)
    (fun i => (solve i).map Sum.inl)
    (fun j => if j=25 ∨ j=27 then [] else (seed j).map thinFairSelectSeedSymbol) port

private def thinFairSelectCfg (phase : Option ThinFairSelectLabel) (solve : Fin 186 → ThinFairSelectArcWord)
    (seed : Fin 28 → ThinFairSelectSeedWord) : ThinFairSelectHost.Cfg :=
  ⟨phase,thinFairSelectInitial,thinFairSelectTapes solve seed⟩

def steinerUnaryThinFairSelectionStart (raw : ThinFairSelectGraph) (cutoff : List Bool) (n : ℕ)
    (queue : List SteinerThinAdmissionSymbol) (seed : List Bool) : ThinFairSelectHost.Cfg :=
  thinFairSelectCfg (some ThinFairSelectHost.main) (steinerUnaryThinServiceSelectionStart raw cutoff n queue []).stk
    (steinerUnaryThinCanonicalSeedPacketsStart raw seed []).stk

def steinerUnaryThinFairSelectionHalted (solver : ThinFairSelectSolve.Cfg) (seed : ThinFairSelectSeed.Cfg) :
    ThinFairSelectHost.Cfg :=
  thinFairSelectCfg none solver.stk seed.stk

private theorem thinFairSelectUpper (slot : Fin 28) (notSample : slot≠25) (notGraph : slot≠27) :
    thinFairSelectSeedSlots slot=Fin.natAdd 186 slot := by
  fin_cases slot <;> first | rfl | exact False.elim (notSample rfl) | exact False.elim (notGraph rfl)

private theorem thinFairSelectSeedMounted
    (old live : Fin 186 → ThinFairSelectArcWord) (seed : Fin 28 → ThinFairSelectSeedWord)
    (preserved : ∀ i : Fin 186, i≠100 → old i=live i)
    (packet : (seed 25).map thinFairSelectSeedSymbol=(live 100).map Sum.inl)
    (graph : (seed 27).map thinFairSelectSeedSymbol=(live 82).map Sum.inl) :
    StackIndexEmbedding.tapesAt thinFairSelectSeedSlots (fun i => (seed i).map thinFairSelectSeedSymbol)
      (thinFairSelectTapes old (fun _ => [])) = thinFairSelectTapes live seed := by
  funext port
  by_cases mounted : ∃ j, thinFairSelectSeedSlots j=port
  · obtain ⟨j,rfl⟩ := mounted
    rw [StackIndexEmbedding.tapesAt_image]
    by_cases sampleSlot : j=25
    · subst j
      exact packet
    by_cases graphSlot : j=27
    · subst j
      exact graph
    rw [thinFairSelectUpper j sampleSlot graphSlot]
    simp only [thinFairSelectTapes,Fin.addCases_right,sampleSlot,graphSlot,false_or,ite_false]
  · have outside (j : Fin 28) : thinFairSelectSeedSlots j≠port := fun same => mounted ⟨j,same⟩
    rw [StackIndexEmbedding.tapesAt_extra _ _ _ outside]
    refine Fin.addCases (m := 186) (n := 28) ?_ ?_ port outside
    · intro i off
      have different : i≠100 := fun same => off 25 (by subst i; rfl)
      simp only [thinFairSelectTapes,Fin.addCases_left,preserved i different]
    · intro j off
      by_cases sampleSlot : j=25
      · simp only [thinFairSelectTapes,Fin.addCases_right,sampleSlot,true_or,ite_true]
      by_cases graphSlot : j=27
      · simp only [thinFairSelectTapes,Fin.addCases_right,graphSlot,or_true,ite_true]
      exact (off j (thinFairSelectUpper j sampleSlot graphSlot)).elim

private theorem thinFairSelectSolveMounted (low : Fin 186 → ThinFairSelectArcWord) (seed : Fin 28 → ThinFairSelectSeedWord) :
    StackIndexEmbedding.tapesAt thinFairSelectSolveSlots (fun i => (low i).map Sum.inl)
      (thinFairSelectTapes (fun _ => []) seed) = thinFairSelectTapes low seed := by
  funext port
  refine Fin.addCases (m := 186) (n := 28) ?_ ?_ port
  · intro i
    change StackIndexEmbedding.tapesAt thinFairSelectSolveSlots _ _ (thinFairSelectSolveSlots i)=_
    rw [StackIndexEmbedding.tapesAt_image]
    simp only [thinFairSelectTapes,Fin.addCases_left]
  · intro j
    rw [StackIndexEmbedding.tapesAt_extra]
    · simp only [thinFairSelectTapes,Fin.addCases_right]
    · intro i same
      have values := congrArg (fun k : Fin 214 => k.val) same
      change i.val=186+j.val at values
      omega

private theorem thinFairSelectMappedGraph (word : ThinFairSelectGraph) :
    (word.map (Sum.inl : SteinerGraphSeedStartSymbol → SteinerThinSeedPacketSymbol)).map thinFairSelectSeedSymbol =
      (word.map thinFairSelectGraphSymbol).map Sum.inl := by
  rw [List.map_map,List.map_map]
  rfl

private def thinFairSelectThen {first middle last : ThinFairSelectHost.Cfg} {x y : ℕ}
    (before : ThinFairSelectRun first middle x) (after : ThinFairSelectRun middle last y) : ThinFairSelectRun first last (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ before after


private noncomputable def thinFairSelectSeedRun (raw rev : ThinFairSelectGraph) (cutoff : List Bool) (n m width : ℕ)
    (queue : List SteinerThinAdmissionSymbol) (bits : List Bool) (unread : List SteinerSeedWordsSymbol)
    (keys samples : ThinFairSelectGraph) (clock : ℕ)
    (child : EvalsToInTime ThinFairSelectSeed.step (steinerUnaryThinCanonicalSeedPacketsStart raw bits [])
      (some (steinerUnaryThinCanonicalSeedPacketsHalted raw rev m width unread keys samples.reverse)) clock) :
    let seed := steinerUnaryThinCanonicalSeedPacketsHalted raw rev m width unread keys samples.reverse
    ThinFairSelectRun (steinerUnaryThinFairSelectionStart raw cutoff n queue bits)
      (thinFairSelectCfg (some .inspect) (steinerUnaryThinServiceSelectionStart raw cutoff n queue samples).stk seed.stk) clock := by
  intro seed
  let old := steinerUnaryThinServiceSelectionStart raw cutoff n queue []
  let live := steinerUnaryThinServiceSelectionStart raw cutoff n queue samples
  let before := steinerUnaryThinCanonicalSeedPacketsStart raw bits []
  let extra := thinFairSelectTapes old.stk (fun _ => [])
  have lift := StackIndexEmbedding.mountedReturn_run thinFairSelectSeedSlots thinFairSelectSeedTag .inspect extra
    (base := ThinFairSelectSeed.m) (host := thinFairSelectProgram) (fun _ => rfl) child
  change ThinFairSelectRun
    ⟨some ThinFairSelectHost.main,thinFairSelectInitial,StackIndexEmbedding.tapesAt thinFairSelectSeedSlots
      (fun i => (before.stk i).map thinFairSelectSeedSymbol) extra⟩
    ⟨some .inspect,thinFairSelectInitial,StackIndexEmbedding.tapesAt thinFairSelectSeedSlots
      (fun i => (seed.stk i).map thinFairSelectSeedSymbol) extra⟩ clock at lift
  have beforePacket : (before.stk 25).map thinFairSelectSeedSymbol=(old.stk 100).map Sum.inl := rfl
  have beforeGraph : (before.stk 27).map thinFairSelectSeedSymbol=(old.stk 82).map Sum.inl := by
    rw [show old.stk 82=raw.map thinFairSelectGraphSymbol from
      steinerUnaryThinServiceSelectionStart_graph_tape raw cutoff n queue []]
    exact thinFairSelectMappedGraph raw
  have liveTapes : live.stk=Function.update old.stk 100 (samples.reverse.map thinFairSelectGraphSymbol) :=
    steinerUnaryThinServiceSelectionStart_samples_tapes raw cutoff n queue samples
  have afterPacket : (seed.stk 25).map thinFairSelectSeedSymbol=(live.stk 100).map Sum.inl := by
    rw [liveTapes,Function.update_self]
    exact thinFairSelectMappedGraph samples.reverse
  have afterGraph : (seed.stk 27).map thinFairSelectSeedSymbol=(live.stk 82).map Sum.inl := by
    rw [show live.stk 82=raw.map thinFairSelectGraphSymbol from
      steinerUnaryThinServiceSelectionStart_graph_tape raw cutoff n queue samples]
    exact thinFairSelectMappedGraph raw
  have preserve (i : Fin 186) (outside : i≠100) : old.stk i=live.stk i := by
    rw [liveTapes,Function.update_of_ne outside]
  rw [show StackIndexEmbedding.tapesAt thinFairSelectSeedSlots
      (fun i => (before.stk i).map thinFairSelectSeedSymbol) extra = _
      from thinFairSelectSeedMounted old.stk old.stk before.stk (fun _ _ => rfl) beforePacket beforeGraph,
    show StackIndexEmbedding.tapesAt thinFairSelectSeedSlots
      (fun i => (seed.stk i).map thinFairSelectSeedSymbol) extra = _
      from thinFairSelectSeedMounted old.stk live.stk seed.stk preserve afterPacket afterGraph] at lift
  exact lift

private def thinFairSelectInspect (solver : ThinFairSelectSolve.Cfg) (raw rev : ThinFairSelectGraph) (m width : ℕ)
    (head : SteinerSeedWordsSymbol) (tail : List SteinerSeedWordsSymbol) (keys archive : ThinFairSelectGraph) :
    let seed := steinerUnaryThinCanonicalSeedPacketsHalted raw rev m width (head::tail) keys archive
    ThinFairSelectRun (thinFairSelectCfg (some .inspect) solver.stk seed.stk)
      (thinFairSelectCfg (some thinFairSelectEntry) solver.stk seed.stk) 1 := ⟨⟨1,rfl⟩,le_rfl⟩

private noncomputable def thinFairSelectSolveRun (raw : ThinFairSelectGraph) (cutoff : List Bool) (n : ℕ)
    (queue : List SteinerThinAdmissionSymbol) (samples : ThinFairSelectGraph) (seed : ThinFairSelectSeed.Cfg)
    (replayed : steinerUnaryThinServiceReplayMachine.Cfg) (selected marks : List SteinerThinTraceSymbol) (clock : ℕ)
    (child : EvalsToInTime ThinFairSelectSolve.step (steinerUnaryThinServiceSelectionStart raw cutoff n queue samples)
      (some (steinerUnaryThinServiceSelectionHalted replayed selected marks)) clock) :
    ThinFairSelectRun
      (thinFairSelectCfg (some thinFairSelectEntry) (steinerUnaryThinServiceSelectionStart raw cutoff n queue samples).stk seed.stk)
      (steinerUnaryThinFairSelectionHalted (steinerUnaryThinServiceSelectionHalted replayed selected marks) seed) (clock+1) := by
  let first := steinerUnaryThinServiceSelectionStart raw cutoff n queue samples
  let last := steinerUnaryThinServiceSelectionHalted replayed selected marks
  let extra := thinFairSelectTapes (fun _ => []) seed.stk
  have lift := StackIndexEmbedding.mountedReturn_run thinFairSelectSolveSlots thinFairSelectSolveTag .finish extra
    (base := ThinFairSelectSolve.m) (host := thinFairSelectProgram) (fun _ => rfl) child
  change ThinFairSelectRun
    ⟨some thinFairSelectEntry,thinFairSelectInitial,StackIndexEmbedding.tapesAt thinFairSelectSolveSlots
      (fun i => (first.stk i).map Sum.inl) extra⟩
    ⟨some .finish,thinFairSelectInitial,StackIndexEmbedding.tapesAt thinFairSelectSolveSlots
      (fun i => (last.stk i).map Sum.inl) extra⟩ clock at lift
  simp only [extra,thinFairSelectSolveMounted] at lift
  have done : ThinFairSelectRun (thinFairSelectCfg (some .finish) last.stk seed.stk)
      (steinerUnaryThinFairSelectionHalted last seed) 1 := ⟨⟨1,rfl⟩,le_rfl⟩
  exact thinFairSelectThen lift done

/-- The shared sample tape feeds the original-input selector, with exact output and live state. -/
noncomputable def steinerUnaryThinFairSelectionMachine_sampled {n : ℕ}
    (graph requests : List (Fin n × Fin n)) (cutoffBits : List Bool)
    (fair : graph.toFinset → Fin (thinModuloWidth graph.toFinset.card) → Bool) (suffix : List Bool) :
    let G := graph.toFinset
    let m := G.card
    let cutoff := binaryWordValue cutoffBits
    let raw := steinerUnaryOriginalLateGraph graph
    let kept := thinStandaloneArrivals G cutoff requests
    let history := kept.reverse.flatMap steinerForestOriginalRoundArrivalWord
    let factor := thinRoundingFactor n (min n cutoff)
    let arcs := steinerPresentArcQueries G
    let keys := steinerAllArcQueries n
    let cells := steinerUnaryCanonicalThinCells n m
    let sample := thinThresholdsFromFairBits G fair
    let samples := steinerUnaryThinServiceThresholdRows G sample
    let sampleWord := encodeSteinerUnaryThinRoundingSampleStream samples
    let result := steinerThinNativeTraceFrom arcs keys m.bits factor.bits samples m kept cells
    let replies := steinerUnaryCanonicalThinRepliesForFactor G factor sample (fun _ => 0) kept
    let arcWord := encodeSteinerUnaryCutRowStream arcs
    let replayed := steinerUnaryThinServiceReplayHalted raw cutoffBits n history (encodeSteinerUnaryCutRowStream kept)
      factor arcWord m sampleWord (steinerUnaryThinLiveTable result.2).reverse result.1.reverse
    let selected := steinerUnaryThinServiceOriginalRows G cutoff sample requests
    let seed := steinerUnaryThinCanonicalSeedPacketsHalted raw arcWord.reverse m (thinModuloWidth m)
      (Sum.inl false::suffix.map (Sum.inr ∘ some)) [] sampleWord.reverse
    let final := steinerUnaryThinServiceSelectionHalted replayed (encodeSteinerUnaryThinReplyFoldArcs selected)
      (steinerUnaryThinReplyFoldMarkers replies)
    ThinFairSelectRun
      (steinerUnaryThinFairSelectionStart raw cutoffBits n (steinerUnaryThinChronologicalQueue requests)
        (steinerThinCanonicalSeedBitStream G fair++suffix)) (steinerUnaryThinFairSelectionHalted final seed)
      (steinerUnaryThinCanonicalSeedPacketsClock.eval raw.length+
        steinerUnaryThinServiceSelectionClock.eval (steinerUnaryThinServiceReplayInputLength graph requests cutoffBits samples)+2) := by
  intro G m cutoff raw kept history factor arcs keys cells sample samples sampleWord result replies arcWord replayed selected seed final
  let queue := steinerUnaryThinChronologicalQueue requests
  let bits := steinerThinCanonicalSeedBitStream G fair++suffix
  let width := thinModuloWidth m
  let solver := steinerUnaryThinServiceSelectionStart raw cutoffBits n queue sampleWord
  let unread : List SteinerSeedWordsSymbol := suffix.map (Sum.inr ∘ some)
  have prepare := steinerUnaryThinCanonicalSeedPacketsMachine_polytime graph fair suffix []
  dsimp only at prepare
  rw [List.append_nil] at prepare
  have first := thinFairSelectSeedRun raw arcWord.reverse cutoffBits n m width queue bits
    (Sum.inl false::unread) [] sampleWord _ prepare
  have inspect := thinFairSelectInspect solver raw arcWord.reverse m width (Sum.inl false) unread [] sampleWord.reverse
  have old := steinerUnaryThinServiceSelectionMachine_sampled graph requests cutoffBits sample
  have solve := thinFairSelectSolveRun raw cutoffBits n queue sampleWord seed replayed
    (encodeSteinerUnaryThinReplyFoldArcs selected) (steinerUnaryThinReplyFoldMarkers replies) _ old
  have run := thinFairSelectThen (thinFairSelectThen first inspect) solve
  refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
  dsimp only [raw,samples,G]
  omega

/-- The designated output tape is the thin selector's original directed arc word. -/
theorem steinerUnaryThinFairSelectionHalted_output {n : ℕ}
    (replayed : steinerUnaryThinServiceReplayMachine.Cfg) (rows : List (Fin n × Fin n))
    (marks : List SteinerThinTraceSymbol) (seed : ThinFairSelectSeed.Cfg) :
    (steinerUnaryThinFairSelectionHalted
      (steinerUnaryThinServiceSelectionHalted replayed (encodeSteinerUnaryThinReplyFoldArcs rows) marks) seed).stk
      ThinFairSelectHost.k₁ = (encodeSteinerUnaryCutRowStream rows).map (Sum.inl ∘ thinFairSelectGraphSymbol) := by
  change ((steinerUnaryThinServiceSelectionHalted replayed (encodeSteinerUnaryThinReplyFoldArcs rows) marks).stk
    ThinFairSelectSolve.k₁).map Sum.inl = _
  rw [steinerUnaryThinServiceSelectionHalted_output,List.map_map]
  rfl

/-- A failed seed read stops before service, with the original arrivals and graph still available. -/
noncomputable def steinerUnaryThinFairSelectionMachine_short {n : ℕ}
    (graph requests : List (Fin n × Fin n)) (cutoffBits bits : List Bool)
    (short : bits.length<graph.toFinset.card*thinModuloWidth graph.toFinset.card) :
    let m := graph.toFinset.card
    let raw := steinerUnaryOriginalLateGraph graph
    let keys := encodeSteinerUnaryCutRowStream (steinerPresentArcQueries graph.toFinset)
    let queue := steinerUnaryThinChronologicalQueue requests
    let seed := steinerUnaryThinCanonicalSeedPacketsHalted raw keys.reverse m (thinModuloWidth m) [] keys []
    ThinFairSelectRun (steinerUnaryThinFairSelectionStart raw cutoffBits n queue bits)
      (steinerUnaryThinFairSelectionHalted (steinerUnaryThinServiceSelectionStart raw cutoffBits n queue []) seed)
      (steinerUnaryThinRawArcRowsClock.eval raw.length+(2*keys.length+2)+(6*m^2+29*m+28)+2) := by
  intro m raw keys queue seed
  have prepare := steinerUnaryThinCanonicalSeedPacketsMachine_short graph bits [] short
  have first := thinFairSelectSeedRun raw keys.reverse cutoffBits n m (thinModuloWidth m) queue bits [] keys [] _ prepare
  let solver := steinerUnaryThinServiceSelectionStart raw cutoffBits n queue []
  have done : ThinFairSelectRun (thinFairSelectCfg (some .inspect) solver.stk seed.stk)
      (steinerUnaryThinFairSelectionHalted solver seed) 1 := ⟨⟨1,rfl⟩,le_rfl⟩
  have run := thinFairSelectThen first done
  refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
  dsimp only [raw,keys,m]
  omega

end OnlineReachabilityPreservers
