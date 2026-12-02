import OnlineReachabilityPreservers.SteinerUnaryThinFairThresholds
import OnlineReachabilityPreservers.SteinerThinNativeSimpleFairBits
import OnlineReachabilityPreservers.SteinerUnaryThinFairSelection

/-! Run the native simple-route selector directly from the graph, requests, cutoff and fair bits. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev ThinFairSimplePrep := steinerUnaryThinFairThresholdsMachine
private abbrev ThinFairSimpleSolve := steinerUnaryThinServiceSelectionMachine
private abbrev ThinFairSimplePort := Fin 239
private abbrev ThinFairSimpleSymbol := SteinerThinFairSelectionSymbol
private abbrev ThinFairSimpleWord := List ThinFairSimpleSymbol
private abbrev ThinFairSimpleSelectorWord := List (Unit ⊕ SteinerThinAdmissionSymbol)
private abbrev ThinFairSimplePrepWord := List SteinerThinSeedPacketSymbol
private abbrev ThinFairSimpleGraph := List SteinerGraphSeedStartSymbol

private instance : Fintype ThinFairSimplePrep.Λ := ThinFairSimplePrep.ΛFin
private instance : Fintype ThinFairSimplePrep.σ := ThinFairSimplePrep.σFin
private instance : Fintype ThinFairSimpleSolve.Λ := ThinFairSimpleSolve.ΛFin
private instance : Fintype ThinFairSimpleSolve.σ := ThinFairSimpleSolve.σFin

private inductive ThinFairSimpleLabel where
  | prepare (state : ThinFairSimplePrep.Λ)
  | inspect
  | solve (state : ThinFairSimpleSolve.Λ)
  | finish
  deriving Fintype

private abbrev ThinFairSimpleRegister :=
  ThinFairSimplePrep.σ × ThinFairSimpleSolve.σ × Option ThinFairSimpleSymbol
private abbrev ThinFairSimpleCode := StackMachineTag.Program ThinFairSimplePort ThinFairSimpleSymbol
  ThinFairSimpleLabel ThinFairSimpleRegister

private def thinFairSimpleInitial : ThinFairSimpleRegister :=
  (ThinFairSimplePrep.initialState,ThinFairSimpleSolve.initialState,none)

private abbrev thinFairSimpleShared (i : Fin 53) : Prop := i=11 ∨ i=15 ∨ i=25 ∨ i=52

private def thinFairSimpleDestination (i : Fin 53) : Fin 186 :=
  if i=11 then 100 else if i=15 then 84 else if i=25 then 83 else 82

private def thinFairSimplePlace (i : Fin 53) : ThinFairSimplePort :=
  if thinFairSimpleShared i then Fin.castAdd 53 (thinFairSimpleDestination i) else Fin.natAdd 186 i

private theorem thinFairSimplePlace_inj : Function.Injective thinFairSimplePlace := by
  intro first second same
  unfold thinFairSimplePlace at same
  split at same <;> split at same
  · rename_i left right
    rcases left with h|h|h|h <;> rcases right with k|k|k|k <;> subst first <;> subst second <;>
      first | rfl | contradiction
  · have values := congrArg Fin.val same
    have smaller := (thinFairSimpleDestination first).isLt
    change (thinFairSimpleDestination first).val=186+second.val at values
    omega
  · have values := congrArg Fin.val same
    have smaller := (thinFairSimpleDestination second).isLt
    change 186+first.val=(thinFairSimpleDestination second).val at values
    omega
  · apply Fin.ext
    have values := congrArg Fin.val same
    change 186+first.val=186+second.val at values
    omega

private def thinFairSimplePrepSlots : Fin 53 ↪ ThinFairSimplePort := ⟨thinFairSimplePlace,thinFairSimplePlace_inj⟩
private def thinFairSimpleSolveSlots : Fin 186 ↪ ThinFairSimplePort := Fin.castAddEmb 53
private def thinFairSimpleEntry : ThinFairSimpleLabel := .solve ThinFairSimpleSolve.main

private def thinFairSimpleGraphTag (word : SteinerGraphSeedStartSymbol) : Unit ⊕ SteinerThinAdmissionSymbol :=
  Sum.inr (Sum.inl word)

private def thinFairSimpleSymbol : SteinerThinSeedPacketSymbol → ThinFairSimpleSymbol
  | Sum.inl word => Sum.inl (thinFairSimpleGraphTag word)
  | Sum.inr delimiter => Sum.inr delimiter

private def thinFairSimpleRead : ThinFairSimpleSymbol → Option SteinerThinSeedPacketSymbol
  | Sum.inl (Sum.inr (Sum.inl word)) => some (Sum.inl word)
  | Sum.inr delimiter => some (Sum.inr delimiter)
  | _ => none

private def thinFairSimplePrepTag :
    StackMachineTag SteinerThinSeedPacketSymbol ThinFairSimpleSymbol ThinFairSimplePrep.Λ ThinFairSimpleLabel
      ThinFairSimplePrep.σ ThinFairSimpleRegister where
  writeSymbol := thinFairSimpleSymbol
  readSymbol := thinFairSimpleRead
  writeRegister := fun state => (state,ThinFairSimpleSolve.initialState,none)
  readRegister := Prod.fst
  writeLabel := .prepare
  read_written_symbol word := by cases word <;> rfl
  read_written_register _ := rfl

private def thinFairSimpleSolveTag :
    StackMachineTag (Unit ⊕ SteinerThinAdmissionSymbol) ThinFairSimpleSymbol ThinFairSimpleSolve.Λ ThinFairSimpleLabel
      ThinFairSimpleSolve.σ ThinFairSimpleRegister where
  writeSymbol := Sum.inl
  readSymbol := Sum.elim some (fun _ => none)
  writeRegister := fun state => (ThinFairSimplePrep.initialState,state,none)
  readRegister := fun state => state.2.1
  writeLabel := .solve
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def thinFairSimpleProgram : ThinFairSimpleLabel → ThinFairSimpleCode
  | .prepare state => StackIndexEmbedding.statement thinFairSimplePrepSlots
      (thinFairSimplePrepTag.returningStatement .inspect (ThinFairSimplePrep.m state))
  | .inspect => peek 228 (fun _ symbol => (ThinFairSimplePrep.initialState,ThinFairSimpleSolve.initialState,symbol)) <|
      branch (fun state => state.2.2.isSome)
        (load (fun _ => thinFairSimpleInitial) (goto (fun _ => thinFairSimpleEntry)))
        (load (fun _ => thinFairSimpleInitial) halt)
  | .solve state => StackIndexEmbedding.statement thinFairSimpleSolveSlots
      (thinFairSimpleSolveTag.returningStatement .finish (ThinFairSimpleSolve.m state))
  | .finish => halt

/-- Share the original graph and count, then hand off the computed dimension and threshold archive. -/
abbrev steinerUnaryThinFairSimpleSelectionMachine : FinTM2 where
  K := ThinFairSimplePort
  k₀ := 87
  k₁ := 182
  Γ _ := ThinFairSimpleSymbol
  Λ := ThinFairSimpleLabel
  σ := ThinFairSimpleRegister
  main := .prepare ThinFairSimplePrep.main
  initialState := thinFairSimpleInitial
  m := thinFairSimpleProgram

private abbrev ThinFairSimpleHost := steinerUnaryThinFairSimpleSelectionMachine
private abbrev ThinFairSimpleRun (first last : ThinFairSimpleHost.Cfg) (time : ℕ) :=
  EvalsToInTime ThinFairSimpleHost.step first (some last) time

private def thinFairSimpleTapes (solve : Fin 186 → ThinFairSimpleSelectorWord) (prepare : Fin 53 → ThinFairSimplePrepWord)
    (position : ThinFairSimplePort) : ThinFairSimpleWord :=
  Fin.addCases (m := 186) (n := 53) (motive := fun _ => ThinFairSimpleWord)
    (fun i => (solve i).map Sum.inl) (fun j => if thinFairSimpleShared j then [] else (prepare j).map thinFairSimpleSymbol) position

private def thinFairSimpleCfg (phase : Option ThinFairSimpleLabel)
    (solver : ThinFairSimpleSolve.Cfg) (prepare : ThinFairSimplePrep.Cfg) : ThinFairSimpleHost.Cfg :=
  ⟨phase,thinFairSimpleInitial,thinFairSimpleTapes solver.stk prepare.stk⟩

def steinerUnaryThinFairSimpleSelectionStart (raw : ThinFairSimpleGraph) (cutoff : List Bool) (n : ℕ)
    (queue : List SteinerThinAdmissionSymbol) (bits : List Bool) : ThinFairSimpleHost.Cfg :=
  thinFairSimpleCfg (some ThinFairSimpleHost.main) (steinerUnaryThinServiceSelectionStart raw [] n queue [])
    (steinerUnaryThinFairThresholdsStart raw bits cutoff n [])

def steinerUnaryThinFairSimpleSelectionHalted (solver : ThinFairSimpleSolve.Cfg) (prepare : ThinFairSimplePrep.Cfg) :
    ThinFairSimpleHost.Cfg := thinFairSimpleCfg none solver prepare

private theorem thinFairSimplePrepMounted
    (before live : Fin 186 → ThinFairSimpleSelectorWord) (prepare : Fin 53 → ThinFairSimplePrepWord)
    (same : ∀ i, (∀ j, thinFairSimpleShared j → thinFairSimpleDestination j≠i) → before i=live i)
    (shared : ∀ j, thinFairSimpleShared j → (prepare j).map thinFairSimpleSymbol=(live (thinFairSimpleDestination j)).map Sum.inl) :
    StackIndexEmbedding.tapesAt thinFairSimplePrepSlots (fun j => (prepare j).map thinFairSimpleSymbol)
      (thinFairSimpleTapes before (fun _ => [])) = thinFairSimpleTapes live prepare := by
  funext port
  by_cases present : ∃ j, thinFairSimplePrepSlots j=port
  · obtain ⟨j,rfl⟩ := present
    rw [StackIndexEmbedding.tapesAt_image]
    by_cases share : thinFairSimpleShared j
    · have atPort : thinFairSimplePrepSlots j=Fin.castAdd 53 (thinFairSimpleDestination j) := ite_eq_left share
      rw [atPort]
      simpa only [thinFairSimpleTapes,Fin.addCases_left] using shared j share
    · have atPort : thinFairSimplePrepSlots j=Fin.natAdd 186 j := ite_eq_right share
      rw [atPort]
      simp only [thinFairSimpleTapes,Fin.addCases_right,share,ite_false]
  · have outside (j : Fin 53) : thinFairSimplePrepSlots j≠port := fun equal => present ⟨j,equal⟩
    rw [StackIndexEmbedding.tapesAt_extra _ _ _ outside]
    refine Fin.addCases (m := 186) (n := 53) ?_ ?_ port outside
    · intro i excluded
      have miss (j : Fin 53) (share : thinFairSimpleShared j) : thinFairSimpleDestination j≠i := by
        intro equal
        have atPort : thinFairSimplePrepSlots j=Fin.castAdd 53 (thinFairSimpleDestination j) := ite_eq_left share
        exact excluded j (atPort.trans (congrArg (Fin.castAdd 53) equal))
      simp only [thinFairSimpleTapes,Fin.addCases_left,same i miss]
    · intro j excluded
      have share : thinFairSimpleShared j := by
        by_contra separate
        exact excluded j (ite_eq_right separate)
      simp only [thinFairSimpleTapes,Fin.addCases_right,share,ite_true]

private theorem thinFairSimpleSolveMounted (solver : Fin 186 → ThinFairSimpleSelectorWord) (prepare : Fin 53 → ThinFairSimplePrepWord) :
    StackIndexEmbedding.tapesAt thinFairSimpleSolveSlots (fun i => (solver i).map Sum.inl)
      (thinFairSimpleTapes (fun _ => []) prepare) =thinFairSimpleTapes solver prepare := by
  funext port
  refine Fin.addCases (m := 186) (n := 53) ?_ ?_ port
  · intro i
    change StackIndexEmbedding.tapesAt thinFairSimpleSolveSlots _ _ (thinFairSimpleSolveSlots i)=_
    rw [StackIndexEmbedding.tapesAt_image]
    simp only [thinFairSimpleTapes,Fin.addCases_left]
  · intro j
    rw [StackIndexEmbedding.tapesAt_extra]
    · simp only [thinFairSimpleTapes,Fin.addCases_right]
    · intro i equal
      have values := congrArg (fun k : Fin 239 => k.val) equal
      change i.val=186+j.val at values
      omega

private theorem thinFairSimpleMapped (word : ThinFairSimpleGraph) :
    (word.map Sum.inl).map thinFairSimpleSymbol=(word.map thinFairSimpleGraphTag).map Sum.inl := by
  simp only [List.map_map]
  rfl

private theorem thinFairSimpleLowerTapes {α β : Type} {lower upper : ℕ} (tag : α → β)
    (old new : Fin lower → α) (carry : Fin upper → β) (cutoff : Fin lower)
    (agree : ∀ i, i≠cutoff → old i=new i) (port : Fin (lower+upper)) (other : port≠Fin.castAdd upper cutoff) :
    Fin.addCases (motive := fun _ => β) (fun i => tag (old i)) carry port =
      Fin.addCases (motive := fun _ => β) (fun i => tag (new i)) carry port := by
  refine Fin.addCases (m := lower) (n := upper) ?_ ?_ port other
  · intro i excluded
    have different : i≠cutoff := fun equal => excluded (congrArg (Fin.castAdd upper) equal)
    simp only [Fin.addCases_left,agree i different]
  · intro i _
    simp only [Fin.addCases_right]

set_option maxRecDepth 2048 in
private theorem thinFairSimpleCutoffOnly (raw : ThinFairSimpleGraph) (bits : List Bool) (n : ℕ)
    (queue : List SteinerThinAdmissionSymbol) (i : Fin 186) (other : i≠83) :
    (steinerUnaryThinServiceSelectionStart raw [] n queue []).stk i =
      (steinerUnaryThinServiceSelectionStart raw bits n queue []).stk i := by
  let archived word := steinerUnaryThinArchivedInputTapes raw word n [] []
  let chronological word := (steinerUnaryThinChronologicalAdmissionStart raw word n [] queue).stk
  let ordered word := (steinerUnaryThinOrderedArrivalsStart raw word n queue []).stk
  let factored word := (steinerUnaryThinOrderedFactorStart raw word n queue []).stk
  let canon word := (steinerUnaryThinGraphPreparationStart raw word n queue []).stk
  let dense word := (steinerUnaryThinDensePreparationStart raw word n queue []).stk
  let service word := (steinerUnaryThinServicePreparationStart raw word n queue []).stk
  let replay word := (steinerUnaryThinServiceReplayStart raw word n queue []).stk
  have saved : ∀ j : Fin 87, j≠83 → archived [] j=archived bits j := by
    intro j different
    refine Fin.addCases (m := 82) (n := 5) ?_ ?_ j different
    · intro k _
      simp only [archived,steinerUnaryThinArchivedInputTapes,Fin.addCases_left]
    · intro k excludes
      simp only [archived,steinerUnaryThinArchivedInputTapes,Fin.addCases_right]
      fin_cases k <;> first | rfl | exact False.elim (excludes rfl)
  have rows : ∀ j : Fin 88, j≠83 → chronological [] j=chronological bits j :=
    thinFairSimpleLowerTapes id (archived []) (archived bits) (fun _ : Fin 1 => queue) 83 saved
  have order : ∀ j : Fin 89, j≠83 → ordered [] j=ordered bits j :=
    thinFairSimpleLowerTapes id (chronological []) (chronological bits) (fun _ : Fin 1 => []) 83 rows
  have factor : ∀ j : Fin 90, j≠83 → factored [] j=factored bits j :=
    thinFairSimpleLowerTapes id (ordered []) (ordered bits) (fun _ : Fin 1 => []) 83 order
  have canonical : ∀ j : Fin 93, j≠83 → canon [] j=canon bits j :=
    thinFairSimpleLowerTapes id (factored []) (factored bits) ![[],[],[]] 83 factor
  have cells : ∀ j : Fin 95, j≠83 → dense [] j=dense bits j :=
    thinFairSimpleLowerTapes id (canon []) (canon bits) ![[],[]] 83 canonical
  have setup : ∀ j : Fin 100, j≠83 → service [] j=service bits j :=
    thinFairSimpleLowerTapes id (dense []) (dense bits) (fun _ : Fin 5 => []) 83 cells
  have playback : ∀ j : Fin 180, j≠83 → replay [] j=replay bits j :=
    thinFairSimpleLowerTapes (List.map Sum.inr) (service []) (service bits) (fun j : Fin 80 => if j=0 then [] else []) 83 setup
  change Fin.addCases (motive := fun _ => ThinFairSimpleSelectorWord) (replay []) (fun _ : Fin 6 => []) i =
    Fin.addCases (motive := fun _ => ThinFairSimpleSelectorWord) (replay bits) (fun _ : Fin 6 => []) i
  exact thinFairSimpleLowerTapes id (replay []) (replay bits) (fun _ : Fin 6 => []) 83 playback i other

private theorem thinFairSimpleOtherTape (raw : ThinFairSimpleGraph) (bits : List Bool) (n : ℕ)
    (queue : List SteinerThinAdmissionSymbol) (samples : ThinFairSimpleGraph) (i : Fin 186)
    (apart : ∀ j, thinFairSimpleShared j → thinFairSimpleDestination j≠i) :
    (steinerUnaryThinServiceSelectionStart raw [] n queue []).stk i =
      (steinerUnaryThinServiceSelectionStart raw bits n queue samples).stk i := by
  have notCutoff : i≠83 := (apart 25 (Or.inr (Or.inr (Or.inl rfl)))).symm
  have notSamples : i≠100 := (apart 11 (Or.inl rfl)).symm
  rw [steinerUnaryThinServiceSelectionStart_samples_tapes raw bits n queue samples,Function.update_of_ne notSamples]
  exact thinFairSimpleCutoffOnly raw bits n queue i notCutoff

private def thinFairSimpleThen {first middle last : ThinFairSimpleHost.Cfg} {x y : ℕ}
    (before : ThinFairSimpleRun first middle x) (after : ThinFairSimpleRun middle last y) :
    ThinFairSimpleRun first last (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ before after

private def thinFairSimpleCutoffWord (bits : List Bool) : ThinFairSimpleGraph :=
  bits.map (steinerGraphSeedWordSymbol ∘ some)

private def thinFairSimpleCountWord (n : ℕ) : ThinFairSimpleGraph :=
  List.replicate n (steinerGraphSeedWordSymbol (some true))

private theorem thinFairSimpleSharedTapes (prep : ThinFairSimplePrep.Cfg)
    (raw : ThinFairSimpleGraph) (bits : List Bool) (n : ℕ) (queue : List SteinerThinAdmissionSymbol)
    (samples : ThinFairSimpleGraph) (archive : prep.stk 11=samples.reverse.map Sum.inl)
    (count : prep.stk 15=(thinFairSimpleCountWord n).map Sum.inl)
    (cutoff : prep.stk 25=(thinFairSimpleCutoffWord bits).map Sum.inl) (graph : prep.stk 52=raw.map Sum.inl) :
    ∀ j, thinFairSimpleShared j → (prep.stk j).map thinFairSimpleSymbol =
      ((steinerUnaryThinServiceSelectionStart raw bits n queue samples).stk (thinFairSimpleDestination j)).map Sum.inl := by
  intro j share
  rcases share with equal|equal|equal|equal
  · subst j
    change (prep.stk 11).map thinFairSimpleSymbol=((steinerUnaryThinServiceSelectionStart raw bits n queue samples).stk 100).map Sum.inl
    rw [archive,steinerUnaryThinServiceSelectionStart_samples_tapes,Function.update_self]
    exact thinFairSimpleMapped _
  · subst j
    change (prep.stk 15).map thinFairSimpleSymbol =
      ((((thinFairSimpleCountWord n).map (Sum.inl : SteinerGraphSeedStartSymbol → SteinerThinAdmissionSymbol)).map Sum.inr)).map Sum.inl
    rw [count,thinFairSimpleMapped,List.map_map (f := Sum.inl) (g := Sum.inr)]
    rfl
  · subst j
    change (prep.stk 25).map thinFairSimpleSymbol =
      ((bits.map (fun b => (Sum.inl (steinerGraphSeedWordSymbol (some b)) : SteinerThinAdmissionSymbol))).map Sum.inr).map Sum.inl
    rw [cutoff,thinFairSimpleMapped]
    simp only [thinFairSimpleCutoffWord,List.map_map]
    rfl
  · subst j
    change (prep.stk 52).map thinFairSimpleSymbol=((steinerUnaryThinServiceSelectionStart raw bits n queue samples).stk 82).map Sum.inl
    rw [graph,steinerUnaryThinServiceSelectionStart_graph_tape]
    exact thinFairSimpleMapped _

private noncomputable def thinFairSimplePrepareRun (raw : ThinFairSimpleGraph) (cutoff : List Bool) (n : ℕ)
    (queue : List SteinerThinAdmissionSymbol) (bits admission : List Bool) (samples : ThinFairSimpleGraph)
    (scaled : steinerUnaryThinScaledPacketPreparationMachine.Cfg) (seed : steinerUnaryThinCanonicalSeedPacketsMachine.Cfg)
    (clock : ℕ)
    (child : EvalsToInTime ThinFairSimplePrep.step (steinerUnaryThinFairThresholdsStart raw bits cutoff n [])
      (some (steinerUnaryThinFairThresholdsHalted scaled seed)) clock)
    (archive : (steinerUnaryThinFairThresholdsHalted scaled seed).stk 11=samples.reverse.map Sum.inl)
    (count : (steinerUnaryThinFairThresholdsHalted scaled seed).stk 15=(thinFairSimpleCountWord n).map Sum.inl)
    (dimension : (steinerUnaryThinFairThresholdsHalted scaled seed).stk 25=(thinFairSimpleCutoffWord admission).map Sum.inl)
    (graph : (steinerUnaryThinFairThresholdsHalted scaled seed).stk 52=raw.map Sum.inl) :
    ThinFairSimpleRun (steinerUnaryThinFairSimpleSelectionStart raw cutoff n queue bits)
      (thinFairSimpleCfg (some .inspect) (steinerUnaryThinServiceSelectionStart raw admission n queue samples)
        (steinerUnaryThinFairThresholdsHalted scaled seed)) clock := by
  let first := steinerUnaryThinFairThresholdsStart raw bits cutoff n []
  let last := steinerUnaryThinFairThresholdsHalted scaled seed
  let old := steinerUnaryThinServiceSelectionStart raw [] n queue []
  let live := steinerUnaryThinServiceSelectionStart raw admission n queue samples
  let extra := thinFairSimpleTapes old.stk (fun _ => [])
  have run := StackIndexEmbedding.mountedReturn_run thinFairSimplePrepSlots thinFairSimplePrepTag .inspect extra
    (base := ThinFairSimplePrep.m) (host := thinFairSimpleProgram) (fun _ => rfl) child
  change ThinFairSimpleRun
    ⟨some ThinFairSimpleHost.main,thinFairSimpleInitial,StackIndexEmbedding.tapesAt thinFairSimplePrepSlots
      (fun i => (first.stk i).map thinFairSimpleSymbol) extra⟩
    ⟨some .inspect,thinFairSimpleInitial,StackIndexEmbedding.tapesAt thinFairSimplePrepSlots
      (fun i => (last.stk i).map thinFairSimpleSymbol) extra⟩ clock at run
  have start := thinFairSimpleSharedTapes first raw [] n queue [] rfl rfl rfl rfl
  have finish := thinFairSimpleSharedTapes last raw admission n queue samples archive count dimension graph
  rw [show StackIndexEmbedding.tapesAt thinFairSimplePrepSlots (fun i => (first.stk i).map thinFairSimpleSymbol) extra = _ from
      thinFairSimplePrepMounted old.stk old.stk first.stk (fun _ _ => rfl) start,
    show StackIndexEmbedding.tapesAt thinFairSimplePrepSlots (fun i => (last.stk i).map thinFairSimpleSymbol) extra = _ from
      thinFairSimplePrepMounted old.stk live.stk last.stk (thinFairSimpleOtherTape raw admission n queue samples) finish] at run
  exact run

private noncomputable def thinFairSimpleSolveRun (raw : ThinFairSimpleGraph) (admission : List Bool) (n : ℕ)
    (queue : List SteinerThinAdmissionSymbol) (samples : ThinFairSimpleGraph) (prep : ThinFairSimplePrep.Cfg)
    (replayed : steinerUnaryThinServiceReplayMachine.Cfg) (selected marks : List SteinerThinTraceSymbol) (clock : ℕ)
    (child : EvalsToInTime ThinFairSimpleSolve.step (steinerUnaryThinServiceSelectionStart raw admission n queue samples)
      (some (steinerUnaryThinServiceSelectionHalted replayed selected marks)) clock) :
    let first := steinerUnaryThinServiceSelectionStart raw admission n queue samples
    let last := steinerUnaryThinServiceSelectionHalted replayed selected marks
    ThinFairSimpleRun (thinFairSimpleCfg (some thinFairSimpleEntry) first prep)
      (steinerUnaryThinFairSimpleSelectionHalted last prep) (clock+1) := by
  intro first last
  let extra := thinFairSimpleTapes (fun _ => []) prep.stk
  have run := StackIndexEmbedding.mountedReturn_run thinFairSimpleSolveSlots thinFairSimpleSolveTag .finish extra
    (base := ThinFairSimpleSolve.m) (host := thinFairSimpleProgram) (fun _ => rfl) child
  change ThinFairSimpleRun
    ⟨some thinFairSimpleEntry,thinFairSimpleInitial,StackIndexEmbedding.tapesAt thinFairSimpleSolveSlots
      (fun i => (first.stk i).map Sum.inl) extra⟩
    ⟨some .finish,thinFairSimpleInitial,StackIndexEmbedding.tapesAt thinFairSimpleSolveSlots
      (fun i => (last.stk i).map Sum.inl) extra⟩ _ at run
  simp only [extra,thinFairSimpleSolveMounted] at run
  have done : ThinFairSimpleRun (thinFairSimpleCfg (some .finish) last prep)
    (steinerUnaryThinFairSimpleSelectionHalted last prep) 1 := ⟨⟨1,rfl⟩,le_rfl⟩
  exact thinFairSimpleThen run done

/-- After native seed decoding and rescaling, the existing selector serves the original chronological trace. -/
noncomputable def steinerUnaryThinFairSimpleSelectionMachine_sampled {n : ℕ} (graph requests : List (Fin n × Fin n))
    (cutoffBits : List Bool) (fair : graph.toFinset → Fin (thinModuloWidth graph.toFinset.card) → Bool) (suffix : List Bool) :
    let G := graph.toFinset
    let m := G.card
    let cutoff := binaryWordValue cutoffBits
    let raw := steinerUnaryOriginalLateGraph graph
    let kept := distinctNonselfTrace requests
    let history := kept.reverse.flatMap steinerForestOriginalRoundArrivalWord
    let A := thinRoundingFactor n (min n cutoff)
    let B := thinRoundingFactor n n
    let arcs := steinerPresentArcQueries G
    let keys := steinerAllArcQueries n
    let cells := steinerUnaryCanonicalThinCells n m
    let sample := thinThresholdsFromFairBits G fair
    let original := steinerUnaryThinServiceThresholdRows G sample
    let samples := steinerUnaryThinServiceSimpleThresholdRows G cutoff sample
    let sampleWord := encodeSteinerUnaryThinRoundingSampleStream samples
    let result := steinerThinNativeTraceFrom arcs keys m.bits A.bits original m kept cells
    let replies := steinerUnaryCanonicalThinRepliesForFactor G A sample (fun _ => 0) kept
    let arcWord := encodeSteinerUnaryCutRowStream arcs
    let replayed := steinerUnaryThinServiceReplayHalted raw n.bits n history (encodeSteinerUnaryCutRowStream kept)
      B arcWord m sampleWord (steinerUnaryThinLiveTable result.2).reverse result.1.reverse
    let selected := steinerUnaryThinServiceSimpleRows G cutoff sample requests
    let seed := steinerUnaryThinCanonicalSeedPacketsHalted raw arcWord.reverse m (thinModuloWidth m)
      (Sum.inl false::suffix.map (Sum.inr ∘ some)) [] (encodeSteinerUnaryThinRoundingSampleStream original).reverse
    let scale := steinerUnaryThinScaledPacketPreparationHalted cutoffBits n A B sampleWord.reverse
    let prepared := steinerUnaryThinFairThresholdsHalted scale seed
    let final := steinerUnaryThinServiceSelectionHalted replayed (encodeSteinerUnaryThinReplyFoldArcs selected)
      (steinerUnaryThinReplyFoldMarkers replies)
    let X := steinerUnaryThinServiceSimpleSourceLength graph requests cutoffBits
    ThinFairSimpleRun
      (steinerUnaryThinFairSimpleSelectionStart raw cutoffBits n (steinerUnaryThinChronologicalQueue requests)
        (steinerThinCanonicalSeedBitStream G fair++suffix)) (steinerUnaryThinFairSimpleSelectionHalted final prepared)
      (steinerUnaryThinFairThresholdsClock.eval X+steinerUnaryThinServiceSimpleSourceClock.eval X+2) := by
  intro G m cutoff raw kept history A B arcs keys cells sample original samples sampleWord result replies arcWord replayed selected
    seed scale prepared final X
  let queue := steinerUnaryThinChronologicalQueue requests
  let bits := steinerThinCanonicalSeedBitStream G fair++suffix
  let solver := steinerUnaryThinServiceSelectionStart raw n.bits n queue sampleWord
  have generated := steinerUnaryThinFairThresholdsMachine_sampled graph cutoffBits fair suffix []
  dsimp only at generated
  rw [List.append_nil] at generated
  have prepare := thinFairSimplePrepareRun raw cutoffBits n queue bits n.bits sampleWord scale seed _ generated rfl rfl rfl rfl
  have inspect : ThinFairSimpleRun (thinFairSimpleCfg (some .inspect) solver prepared)
    (thinFairSimpleCfg (some thinFairSimpleEntry) solver prepared) 1 := ⟨⟨1,rfl⟩,le_rfl⟩
  have previous := steinerUnaryThinServiceSelectionMachine_simple graph requests cutoff sample
  have solve := thinFairSimpleSolveRun raw n.bits n queue sampleWord prepared replayed
    (encodeSteinerUnaryThinReplyFoldArcs selected) (steinerUnaryThinReplyFoldMarkers replies) _ previous
  have run := thinFairSimpleThen (thinFairSimpleThen prepare inspect) solve
  have prepBound := steinerUnaryThinFairThresholdsClock_le graph requests cutoffBits
  have solveBound : steinerUnaryThinServiceSelectionClock.eval
      (steinerUnaryThinServiceReplayInputLength graph requests n.bits samples)≤
      steinerUnaryThinServiceSimpleSourceClock.eval X :=
    steinerUnaryThinServiceSimpleClock_le graph requests cutoffBits sample
  dsimp only [G,raw,X] at prepBound solveBound ⊢
  refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
  change _+1+((steinerUnaryThinServiceSelectionClock.eval
    (steinerUnaryThinServiceReplayInputLength graph requests n.bits samples))+1)≤_
  omega

/-- The designated output tape is the exact original directed arc encoding. -/
theorem steinerUnaryThinFairSimpleSelectionHalted_output {n : ℕ}
    (replayed : steinerUnaryThinServiceReplayMachine.Cfg) (rows : List (Fin n × Fin n))
    (marks : List SteinerThinTraceSymbol) (prep : ThinFairSimplePrep.Cfg) :
    (steinerUnaryThinFairSimpleSelectionHalted
      (steinerUnaryThinServiceSelectionHalted replayed (encodeSteinerUnaryThinReplyFoldArcs rows) marks) prep).stk
        ThinFairSimpleHost.k₁ = (encodeSteinerUnaryCutRowStream rows).map (Sum.inl ∘ thinFairSimpleGraphTag) := by
  change ((steinerUnaryThinServiceSelectionHalted replayed (encodeSteinerUnaryThinReplyFoldArcs rows) marks).stk
    ThinFairSimpleSolve.k₁).map Sum.inl = _
  rw [steinerUnaryThinServiceSelectionHalted_output,List.map_map]
  rfl

/-- A short seed stops before service and leaves the raw demand queue and graph available. -/
noncomputable def steinerUnaryThinFairSimpleSelectionMachine_short {n : ℕ} (graph requests : List (Fin n × Fin n))
    (cutoff bits : List Bool) (short : bits.length<graph.toFinset.card*thinModuloWidth graph.toFinset.card) :
    let m := graph.toFinset.card
    let raw := steinerUnaryOriginalLateGraph graph
    let keys := encodeSteinerUnaryCutRowStream (steinerPresentArcQueries graph.toFinset)
    let queue := steinerUnaryThinChronologicalQueue requests
    let seed := steinerUnaryThinCanonicalSeedPacketsHalted raw keys.reverse m (thinModuloWidth m) [] keys []
    let scale := steinerUnaryThinScaledPacketPreparationStart cutoff n [] []
    let prepared := steinerUnaryThinFairThresholdsHalted scale seed
    ThinFairSimpleRun (steinerUnaryThinFairSimpleSelectionStart raw cutoff n queue bits)
      (steinerUnaryThinFairSimpleSelectionHalted (steinerUnaryThinServiceSelectionStart raw [] n queue []) prepared)
      (steinerUnaryThinRawArcRowsClock.eval raw.length+(2*keys.length+2)+(6*m^2+29*m+28)+3) := by
  intro m raw keys queue seed scale prepared
  let solver := steinerUnaryThinServiceSelectionStart raw [] n queue []
  have native := steinerUnaryThinFairThresholdsMachine_short graph cutoff bits [] short
  have prepare := thinFairSimplePrepareRun raw cutoff n queue bits [] [] scale seed _ native rfl rfl rfl rfl
  have stop : ThinFairSimpleRun (thinFairSimpleCfg (some .inspect) solver prepared)
      (steinerUnaryThinFairSimpleSelectionHalted solver prepared) 1 := ⟨⟨1,rfl⟩,le_rfl⟩
  have run := thinFairSimpleThen prepare stop
  refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
  dsimp only [raw,keys,m]
  omega

end OnlineReachabilityPreservers
