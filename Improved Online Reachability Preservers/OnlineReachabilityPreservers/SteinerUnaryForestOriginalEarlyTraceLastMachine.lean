import OnlineReachabilityPreservers.SteinerUnaryForestOriginalEarlyCompletionMachine
import OnlineReachabilityPreservers.SteinerStackWordCopy

/-! Select the final graph in the chronological native early archive. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev EarlyLastSymbol := SteinerForestScheduledLegEndpointSymbol
private abbrev EarlyLastWord := List EarlyLastSymbol
private abbrev EarlyLastTapes := Fin 4 → EarlyLastWord
private abbrev EarlyLastRegister := Option EarlyLastSymbol

private instance : Fintype EarlyLastSymbol := steinerUnaryForestOriginalEarlyCompletionMachine.Γk₀Fin
private instance : DecidableEq SteinerForestRoundingJobLegSymbol :=
  inferInstanceAs (DecidableEq (Bool ⊕ (SteinerUnaryRoundingRowSymbol ⊕ SteinerSeedLowCellLookupSymbol)))
private instance : DecidableEq SteinerForestOriginalTierPacketSymbol :=
  inferInstanceAs (DecidableEq (Unit ⊕ (SteinerForestOriginalRankedTierSymbol ⊕ SteinerSeedLowCellLookupSymbol)))
private instance : DecidableEq SteinerForestScheduledJobChoiceSymbol :=
  inferInstanceAs (DecidableEq (Option SteinerForestScheduledTierOutcome ⊕ SteinerForestScheduledTierFrameSymbol))
private instance : DecidableEq SteinerGraphSeedStartSymbol :=
  inferInstanceAs (DecidableEq (Unit ⊕ (Bool ⊕ (Bool ⊕ Option Bool))))
private instance : DecidableEq EarlyLastSymbol :=
  inferInstanceAs (DecidableEq (Unit ⊕ (SteinerGraphSeedStartSymbol ⊕ SteinerForestScheduledJobChoiceSymbol)))
private def earlyLastDivider : EarlyLastSymbol := Sum.inl ()

private inductive EarlyLastLabel where
  | copy | restore | drop | take
  deriving DecidableEq

private instance : Fintype EarlyLastLabel where
  elems := {.copy,.restore,.drop,.take}
  complete stage := by cases stage <;> decide

private abbrev EarlyLastCode := StackMachineTag.Program (Fin 4) EarlyLastSymbol EarlyLastLabel EarlyLastRegister

private def earlyLastCopy : StackWordCopy (Fin 4) EarlyLastSymbol EarlyLastLabel EarlyLastRegister where
  source := 0
  scratch := 2
  destination := 1
  source_scratch := by decide
  source_destination := by decide
  scratch_destination := by decide
  scan := .copy
  restore := .restore
  after := some .drop
  initial := none
  record := id
  read := id
  read_record _ := rfl

private def earlyLastPart : StackPrefixMove (Fin 4) EarlyLastSymbol EarlyLastLabel EarlyLastRegister where
  source := 1
  destination := 3
  apart := by decide
  delimiter := some earlyLastDivider
  insert := []
  again := .take
  after := none
  initial := none
  record := id
  read := id
  read_record _ := rfl

private def earlyLastProgram : EarlyLastLabel → EarlyLastCode
  | .copy => earlyLastCopy.scanCode
  | .restore => earlyLastCopy.restorePart.code
  | .drop => pop 1 (fun _ _ => none) (goto fun _ => .take)
  | .take => earlyLastPart.code

/-- Return the last early purchase frame in the actual serialized archive. -/
abbrev steinerUnaryForestOriginalEarlyTraceLastMachine : FinTM2 where
  K := Fin 4
  k₀ := 0
  k₁ := 3
  Γ _ := EarlyLastSymbol
  Λ := EarlyLastLabel
  σ := EarlyLastRegister
  main := .copy
  initialState := none
  m := earlyLastProgram

private abbrev EarlyLastHost := steinerUnaryForestOriginalEarlyTraceLastMachine
private abbrev EarlyLastRun (first last : EarlyLastHost.Cfg) (ticks : ℕ) :=
  EvalsToInTime EarlyLastHost.step first (some last) ticks

private def earlyLastTapes (archive pending out : EarlyLastWord) : EarlyLastTapes := ![archive,pending,[],out]
private def earlyLastCfg (label : Option EarlyLastLabel) (archive pending out : EarlyLastWord) : EarlyLastHost.Cfg :=
  ⟨label,none,earlyLastTapes archive pending out⟩

/-- The input is the live early purchase transcript, leaving the other tapes vacant. -/
def steinerUnaryForestOriginalEarlyTraceLastStart (archive : EarlyLastWord) : EarlyLastHost.Cfg :=
  earlyLastCfg (some .copy) archive [] []

/-- Preserve the archive and return its last complete purchase frame. -/
def steinerUnaryForestOriginalEarlyTraceLastHalted (archive pending out : EarlyLastWord) : EarlyLastHost.Cfg :=
  earlyLastCfg none archive pending out

private def earlyLastThen {first middle last : EarlyLastHost.Cfg} {x y : ℕ}
    (before : EarlyLastRun first middle x) (after : EarlyLastRun middle last y) : EarlyLastRun first last (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ before after

private theorem earlyLastSetOne (archive pending out word : EarlyLastWord) :
    Function.update (earlyLastTapes archive pending out) 1 word=earlyLastTapes archive word out := by
  funext p
  fin_cases p <;> rfl

private theorem earlyLastSetOut (archive pending out word : EarlyLastWord) :
    Function.update (earlyLastTapes archive pending out) 3 word=earlyLastTapes archive pending word := by
  funext p
  fin_cases p <;> rfl

private def earlyLastCopy_run (archive : EarlyLastWord) :
    EarlyLastRun (steinerUnaryForestOriginalEarlyTraceLastStart archive)
      (earlyLastCfg (some .drop) archive archive.reverse []) (2*archive.length+2) := by
  let start := steinerUnaryForestOriginalEarlyTraceLastStart archive
  have copy := earlyLastCopy.run (host := earlyLastProgram) rfl rfl archive start.stk rfl rfl
  change EarlyLastRun start (⟨some .drop,none,Function.update (earlyLastTapes archive [] []) 1 (archive.reverse++[])⟩) _ at copy
  rw [List.append_nil,earlyLastSetOne] at copy
  exact copy

private def earlyLastDrop_run (archive reversed : EarlyLastWord) :
    EarlyLastRun (earlyLastCfg (some .drop) archive reversed [])
      (earlyLastCfg (some .take) archive reversed.tail []) 1 := by
  refine ⟨⟨1,?_⟩,le_rfl⟩
  change (some ⟨some EarlyLastLabel.take,none,Function.update (earlyLastTapes archive reversed []) 1 reversed.tail⟩ :
    Option EarlyLastHost.Cfg)=_
  rw [earlyLastSetOne]
  rfl

private noncomputable def earlyLastTake_run (archive packet older : EarlyLastWord)
    (safe : earlyLastDivider ∉ packet) (stop : earlyLastPart.accept older.head?=false) :
    EarlyLastRun (earlyLastCfg (some .take) archive (packet.reverse++older) [])
      (steinerUnaryForestOriginalEarlyTraceLastHalted archive older.tail packet) (packet.length+1) := by
  let working := earlyLastTapes archive (packet.reverse++older) []
  have permitted (value : EarlyLastSymbol) (present : value ∈ packet.reverse) :
      earlyLastPart.accept (some value)=true := by
    simp only [StackPrefixMove.accept,earlyLastPart]
    exact decide_eq_true (fun same => safe (Option.some.inj same ▸ List.mem_reverse.mp present))
  have run := earlyLastPart.run (host := earlyLastProgram) rfl packet.reverse older working rfl permitted stop
  change EarlyLastRun (earlyLastCfg (some .take) archive (packet.reverse++older) [])
    (⟨none,none,earlyLastPart.afterTapes packet.reverse older working⟩) (packet.reverse.length+1) at run
  have vacant : earlyLastTapes archive (packet.reverse++older) [] 3=[] := rfl
  simp only [StackPrefixMove.afterTapes,earlyLastPart,working,List.nil_append,List.reverse_reverse,vacant,List.append_nil,
    earlyLastSetOut,earlyLastSetOne,List.length_reverse] at run
  exact run

private noncomputable def earlyLastRead (archive packet older : EarlyLastWord)
    (shape : archive.reverse.tail=packet.reverse++older) (safe : earlyLastDivider ∉ packet)
    (stop : earlyLastPart.accept older.head?=false) :
    EarlyLastRun (steinerUnaryForestOriginalEarlyTraceLastStart archive)
      (steinerUnaryForestOriginalEarlyTraceLastHalted archive older.tail packet) (3*archive.length+4) := by
  have drop := earlyLastDrop_run archive archive.reverse
  rw [shape] at drop
  have all := earlyLastThen (earlyLastThen (earlyLastCopy_run archive) drop) (earlyLastTake_run archive packet older safe stop)
  have bound := congrArg List.length shape
  simp only [List.length_tail,List.length_reverse,List.length_append] at bound
  exact ⟨all.toEvalsTo,all.steps_le_m.trans (by omega)⟩

private theorem earlyLastGraphSafe {n : ℕ} (G : Arcs (Fin n)) :
    earlyLastDivider ∉ steinerForestCanonicalRoundGraphWord G := by
  intro member
  simp only [steinerForestCanonicalRoundGraphWord,List.mem_cons,List.mem_map] at member
  rcases member with same | ⟨_,_,same⟩ <;> cases same

private theorem earlyLastTraceBoundary {n : ℕ} (graphs : List (Arcs (Fin n))) :
    earlyLastPart.accept (steinerForestOriginalEarlyTraceWord graphs).reverse.head?=false := by
  cases graphs using List.reverseRecOn with
  | nil => rfl
  | append_singleton previous final =>
    simp only [steinerForestOriginalEarlyTraceWord,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,
      List.append_nil,List.reverse_append,List.reverse_cons,List.append_assoc,List.singleton_append]
    rfl

/-- An empty early trace yields no graph frame. A nonempty trace supplies the exact final one. -/
def steinerForestOriginalEarlyLastPacket {n : ℕ} (graphs : List (Arcs (Fin n))) : EarlyLastWord :=
  (graphs.map steinerForestCanonicalRoundGraphWord).getLastD []

/-- Extract the last native early graph with linear work in the emitted trace length. -/
noncomputable def steinerUnaryForestOriginalEarlyTraceLastMachine_run {n : ℕ} (graphs : List (Arcs (Fin n))) :
    let archive := steinerForestOriginalEarlyTraceWord graphs
    let older := (steinerForestOriginalEarlyTraceWord graphs.dropLast).reverse.tail
    EarlyLastRun (steinerUnaryForestOriginalEarlyTraceLastStart archive)
      (steinerUnaryForestOriginalEarlyTraceLastHalted archive older (steinerForestOriginalEarlyLastPacket graphs))
      (3*archive.length+4) := by
  intro archive older
  cases graphs using List.reverseRecOn with
  | nil => exact earlyLastRead [] [] [] rfl (List.not_mem_nil) rfl
  | append_singleton previous final =>
    let packet := steinerForestCanonicalRoundGraphWord final
    let rest := (steinerForestOriginalEarlyTraceWord previous).reverse
    have shape : archive.reverse.tail=packet.reverse++rest := by
      simp only [archive,packet,rest,steinerForestOriginalEarlyTraceWord,List.flatMap_append,List.flatMap_cons,
        List.flatMap_nil,List.append_nil,List.reverse_append,List.reverse_singleton,List.singleton_append]
      rfl
    have run := earlyLastRead archive packet rest shape (earlyLastGraphSafe final) (earlyLastTraceBoundary previous)
    change EarlyLastRun (steinerUnaryForestOriginalEarlyTraceLastStart archive)
      (steinerUnaryForestOriginalEarlyTraceLastHalted archive older (steinerForestOriginalEarlyLastPacket (previous++[final])))
      (3*archive.length+4)
    simp only [older,List.dropLast_concat,steinerForestOriginalEarlyLastPacket,List.map_append,List.map_singleton,List.getLastD_concat]
    exact run

end OnlineReachabilityPreservers
