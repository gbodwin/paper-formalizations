import OnlineReachabilityPreservers.SteinerUnaryForestOriginalEarlyCompletionMachine

/-! Run the active and fallback stages of the original early replay in one native program. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev OriginalEarlyReplaySymbol := SteinerForestScheduledLegEndpointSymbol
private abbrev OriginalEarlyReplayWord := List OriginalEarlyReplaySymbol
private abbrev OriginalEarlyReplayActive (h : ℕ) := steinerUnaryForestOriginalActiveReplayMachine h
private abbrev OriginalEarlyReplayActiveLabel := (OriginalEarlyReplayActive 0).Λ
private abbrev OriginalEarlyReplayActiveRegister := (OriginalEarlyReplayActive 0).σ
private abbrev OriginalEarlyReplayCompletion := steinerUnaryForestOriginalEarlyCompletionMachine
private def originalEarlyReplayBoundary : OriginalEarlyReplaySymbol := Sum.inl ()

/-- Supply the original graph and empty graph, followed by the prepared active replay input. -/
def encodeSteinerForestOriginalEarlyReplay {n : ℕ} (h : ℕ) (graph past : List (Fin n × Fin n))
    (tape : List Bool) (prior : Arcs (Fin n)) (future : List (Fin n × Fin n)) : List SteinerForestScheduledLegEndpointSymbol :=
  encodeSteinerForestOriginalEarlyCompletion graph.toFinset (encodeSteinerForestOriginalActiveReplay h graph past tape prior future)

/-- A finite tape gives the original early recurrence or the exact exhausted-tape fallback trace. -/
noncomputable def steinerForestOriginalEarlyReplayPurchases {n : ℕ} (h : ℕ) (graph past : List (Fin n × Fin n))
    (tape : List Bool) (prior : Arcs (Fin n)) : List (Fin n × Fin n) → List (Arcs (Fin n))
  | [] => []
  | demand::future =>
    if tape.length < steinerBitBudget graph.toFinset h then steinerForestOriginalFallbackPurchases graph.toFinset false (demand::future)
    else match steinerForestOriginalReplaySeed h graph tape with
      | none => steinerForestOriginalFallbackPurchases graph.toFinset false (demand::future)
      | some decoded => earlyPersistentRoundReplayFrom graph.toFinset h decoded.1.1 past (false,prior) (demand::future)

private instance : DecidableEq SteinerForestRoundingJobLegSymbol :=
  inferInstanceAs (DecidableEq (Bool ⊕ (SteinerUnaryRoundingRowSymbol ⊕ SteinerSeedLowCellLookupSymbol)))
private instance : DecidableEq SteinerForestOriginalTierPacketSymbol :=
  inferInstanceAs (DecidableEq (Unit ⊕ (SteinerForestOriginalRankedTierSymbol ⊕ SteinerSeedLowCellLookupSymbol)))
private instance : DecidableEq SteinerForestScheduledJobChoiceSymbol :=
  inferInstanceAs (DecidableEq (Option SteinerForestScheduledTierOutcome ⊕ SteinerForestScheduledTierFrameSymbol))
private instance : DecidableEq SteinerGraphSeedStartSymbol :=
  inferInstanceAs (DecidableEq (Unit ⊕ (Bool ⊕ (Bool ⊕ Option Bool))))
private instance : Fintype OriginalEarlyReplaySymbol := OriginalEarlyReplayCompletion.Γk₀Fin
private instance : Fintype OriginalEarlyReplayActiveLabel := (OriginalEarlyReplayActive 0).ΛFin
private instance : Fintype OriginalEarlyReplayActiveRegister := (OriginalEarlyReplayActive 0).σFin
private instance : Fintype OriginalEarlyReplayCompletion.Λ := OriginalEarlyReplayCompletion.ΛFin
private instance : Fintype OriginalEarlyReplayCompletion.σ := OriginalEarlyReplayCompletion.σFin

private inductive OriginalEarlyReplayMove where
  | saveOriginal | saveEmpty | restoreGraphs
  deriving DecidableEq
private instance : Fintype OriginalEarlyReplayMove where
  elems := {.saveOriginal,.saveEmpty,.restoreGraphs}
  complete stage := by cases stage <;> decide

private inductive OriginalEarlyReplayLabel where
  | transfer (part : OriginalEarlyReplayMove) | active (label : OriginalEarlyReplayActiveLabel)
  | complete (label : OriginalEarlyReplayCompletion.Λ) | finish
  deriving Fintype

private abbrev OriginalEarlyReplayRegister := Option OriginalEarlyReplaySymbol × OriginalEarlyReplayActiveRegister × OriginalEarlyReplayCompletion.σ
private abbrev OriginalEarlyReplayCode := StackMachineTag.Program (Fin 114) OriginalEarlyReplaySymbol OriginalEarlyReplayLabel OriginalEarlyReplayRegister

private def originalEarlyReplayRegister (mark : Option OriginalEarlyReplaySymbol) : OriginalEarlyReplayRegister :=
  (mark,(OriginalEarlyReplayActive 0).initialState,OriginalEarlyReplayCompletion.initialState)
private def originalEarlyReplayInitial := originalEarlyReplayRegister none
private def originalEarlyReplayActiveEntry : OriginalEarlyReplayLabel := .active (OriginalEarlyReplayActive 0).main
private def originalEarlyReplayCompletionEntry : OriginalEarlyReplayLabel := .complete OriginalEarlyReplayCompletion.main
private def originalEarlyReplayActiveSlots : Fin 113 ↪ Fin 114 := Fin.castLEEmb (by decide)
private def originalEarlyReplayCompletionSlots : Fin 9 ↪ Fin 114 := Fin.castLEEmb (by decide)

private def originalEarlyReplayActiveTag : StackMachineTag OriginalEarlyReplaySymbol OriginalEarlyReplaySymbol OriginalEarlyReplayActiveLabel
    OriginalEarlyReplayLabel OriginalEarlyReplayActiveRegister OriginalEarlyReplayRegister where
  writeSymbol := id
  readSymbol := some
  writeLabel := .active
  writeRegister r := (none,r,OriginalEarlyReplayCompletion.initialState)
  readRegister r := r.2.1
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def originalEarlyReplayCompletionTag : StackMachineTag OriginalEarlyReplaySymbol OriginalEarlyReplaySymbol OriginalEarlyReplayCompletion.Λ
    OriginalEarlyReplayLabel OriginalEarlyReplayCompletion.σ OriginalEarlyReplayRegister where
  writeSymbol := id
  readSymbol := some
  writeLabel := .complete
  writeRegister r := (none,(OriginalEarlyReplayActive 0).initialState,r)
  readRegister r := r.2.2
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def originalEarlyReplayMove (source destination : Fin 114) (different : source ≠ destination)
    (delimiter : Option OriginalEarlyReplaySymbol) (insert : OriginalEarlyReplayWord) (part : OriginalEarlyReplayMove)
    (after : OriginalEarlyReplayLabel) : StackPrefixMove (Fin 114) OriginalEarlyReplaySymbol OriginalEarlyReplayLabel OriginalEarlyReplayRegister where
  source := source
  destination := destination
  apart := different
  delimiter := delimiter
  insert := insert
  again := .transfer part
  after := some after
  initial := originalEarlyReplayInitial
  record := originalEarlyReplayRegister
  read := Prod.fst
  read_record _ := rfl

private def originalEarlyReplayPart : OriginalEarlyReplayMove →
    StackPrefixMove (Fin 114) OriginalEarlyReplaySymbol OriginalEarlyReplayLabel OriginalEarlyReplayRegister
  | .saveOriginal => originalEarlyReplayMove 0 113 (by decide) (some originalEarlyReplayBoundary) [originalEarlyReplayBoundary]
      .saveOriginal (.transfer .saveEmpty)
  | .saveEmpty => originalEarlyReplayMove 0 113 (by decide) (some originalEarlyReplayBoundary) [originalEarlyReplayBoundary]
      .saveEmpty originalEarlyReplayActiveEntry
  | .restoreGraphs => originalEarlyReplayMove 113 0 (by decide) none [] .restoreGraphs originalEarlyReplayCompletionEntry

private def originalEarlyReplayProgram (h : ℕ) : OriginalEarlyReplayLabel → OriginalEarlyReplayCode
  | .transfer part => (originalEarlyReplayPart part).code
  | .active label => StackIndexEmbedding.statement originalEarlyReplayActiveSlots
      (originalEarlyReplayActiveTag.returningStatement (.transfer .restoreGraphs) ((OriginalEarlyReplayActive h).m label))
  | .complete label => StackIndexEmbedding.statement originalEarlyReplayCompletionSlots
      (originalEarlyReplayCompletionTag.returningStatement .finish (OriginalEarlyReplayCompletion.m label))
  | .finish => halt

/-- Run the active stage and complete its chronological graph trace with the exact fallback. -/
abbrev steinerUnaryForestOriginalEarlyReplayMachine (h : ℕ) : FinTM2 where
  K := Fin 114
  k₀ := 0
  k₁ := 0
  Γ _ := OriginalEarlyReplaySymbol
  Λ := OriginalEarlyReplayLabel
  σ := OriginalEarlyReplayRegister
  m := originalEarlyReplayProgram h
  main := .transfer .saveOriginal
  initialState := originalEarlyReplayInitial

private abbrev OriginalEarlyReplayHost := steinerUnaryForestOriginalEarlyReplayMachine
private def originalEarlyReplayTapes (live graphs : OriginalEarlyReplayWord) : Fin 114 → List OriginalEarlyReplaySymbol :=
  Function.update (Function.update (fun _ => []) 113 graphs) 0 live
private def originalEarlyReplayCfg (h : ℕ) (label : Option OriginalEarlyReplayLabel) (live graphs : OriginalEarlyReplayWord) :
    (OriginalEarlyReplayHost h).Cfg := ⟨label,originalEarlyReplayInitial,originalEarlyReplayTapes live graphs⟩
private abbrev OriginalEarlyReplayRun {h : ℕ} (a b : (OriginalEarlyReplayHost h).Cfg) (time : ℕ) :=
  EvalsToInTime (OriginalEarlyReplayHost h).step a (some b) time
private def originalEarlyReplayThen {h : ℕ} {a b c : (OriginalEarlyReplayHost h).Cfg} {x y : ℕ}
    (first : OriginalEarlyReplayRun (h := h) a b x) (second : OriginalEarlyReplayRun (h := h) b c y) :
    OriginalEarlyReplayRun (h := h) a c (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ first second

private theorem originalEarlyReplaySetLive (live stored next : OriginalEarlyReplayWord) :
    Function.update (originalEarlyReplayTapes live stored) 0 next = originalEarlyReplayTapes next stored := Function.update_idem ..
private theorem originalEarlyReplaySetGraphs (live stored next : OriginalEarlyReplayWord) :
    Function.update (originalEarlyReplayTapes live stored) 113 next = originalEarlyReplayTapes live next := by
  unfold originalEarlyReplayTapes
  rw [Function.update_comm (by decide : (0 : Fin 114) ≠ 113),Function.update_idem]
private theorem originalEarlyReplaySingleton (h : ℕ) (label : Option OriginalEarlyReplayLabel) (live : OriginalEarlyReplayWord) :
    originalEarlyReplayCfg h label live [] = ⟨label,originalEarlyReplayInitial,fun slot => if slot = 0 then live else []⟩ := by
  apply congrArg (TM2.Cfg.mk label originalEarlyReplayInitial)
  simp only [originalEarlyReplayTapes,Function.update_eq_self]
  exact funext fun slot => Function.update_apply (fun _ : Fin 114 => []) 0 live slot
private theorem originalEarlyReplayVacant (graphs : OriginalEarlyReplayWord) (port : Fin 114) (small : port.val < 113) :
    originalEarlyReplayTapes [] graphs port = [] := by
  have no113 : port ≠ 113 := fun eq => by have same := congrArg Fin.val eq; omega
  by_cases atLive : port = 0
  · subst port
    exact Function.update_self ..
  · simp [originalEarlyReplayTapes,atLive,no113]

private def originalEarlyReplayGraphFields {n : ℕ} (G : Arcs (Fin n)) : OriginalEarlyReplayWord :=
  steinerForestCanonicalRoundGraphWord G++originalEarlyReplayBoundary::
    (steinerForestCanonicalRoundGraphWord (∅ : Arcs (Fin n))++[originalEarlyReplayBoundary])
private theorem originalEarlyReplayFramed {n : ℕ} (G : Arcs (Fin n)) (live : OriginalEarlyReplayWord) :
    encodeSteinerForestOriginalEarlyCompletion G live = originalEarlyReplayGraphFields G++live := by
  simp only [encodeSteinerForestOriginalEarlyCompletion,originalEarlyReplayGraphFields,List.append_assoc,List.cons_append]
  rfl
private theorem originalEarlyReplayGraphSafe {n : ℕ} (G : Arcs (Fin n)) :
    originalEarlyReplayBoundary ∉ steinerForestCanonicalRoundGraphWord G := by
  intro member
  simp only [steinerForestCanonicalRoundGraphWord,List.mem_cons,List.mem_map] at member
  rcases member with same | ⟨_,_,same⟩ <;> cases same
private theorem originalEarlyReplayAccept (part : StackPrefixMove (Fin 114) OriginalEarlyReplaySymbol OriginalEarlyReplayLabel OriginalEarlyReplayRegister)
    (delimiter : part.delimiter = some originalEarlyReplayBoundary) (word : OriginalEarlyReplayWord) (safe : originalEarlyReplayBoundary ∉ word) :
    ∀ token ∈ word, part.accept (some token) = true := by
  intro token member
  simp only [StackPrefixMove.accept,delimiter]
  exact decide_eq_true (fun same => safe (Option.some.inj same ▸ member))

private def originalEarlyReplayArchive {n : ℕ} (h : ℕ) (G : Arcs (Fin n)) (live : OriginalEarlyReplayWord) :
    let packed := originalEarlyReplayGraphFields G
    OriginalEarlyReplayRun (h := h) (originalEarlyReplayCfg h (some (.transfer .saveOriginal)) (encodeSteinerForestOriginalEarlyCompletion G live) [])
      (originalEarlyReplayCfg h (some originalEarlyReplayActiveEntry) live packed.reverse) packed.length := by
  intro packed
  let original := steinerForestCanonicalRoundGraphWord G
  let emptyGraph := steinerForestCanonicalRoundGraphWord (∅ : Arcs (Fin n))
  let rest := emptyGraph++originalEarlyReplayBoundary::live
  let stored := originalEarlyReplayBoundary::original.reverse
  let first := originalEarlyReplayTapes (original++originalEarlyReplayBoundary::rest) []
  let part := originalEarlyReplayPart .saveOriginal
  have archive := part.run (host := originalEarlyReplayProgram h) rfl original (originalEarlyReplayBoundary::rest) first rfl
    (originalEarlyReplayAccept part rfl original (originalEarlyReplayGraphSafe G)) rfl
  change OriginalEarlyReplayRun (h := h) (originalEarlyReplayCfg h (some (.transfer .saveOriginal)) (encodeSteinerForestOriginalEarlyCompletion G live) [])
    ⟨some (.transfer .saveEmpty),originalEarlyReplayInitial,
      Function.update (Function.update first 113 ([originalEarlyReplayBoundary]++original.reverse++[])) 0 rest⟩ (original.length+1) at archive
  simp only [first,List.append_nil,List.singleton_append,originalEarlyReplaySetGraphs,originalEarlyReplaySetLive] at archive
  let second := originalEarlyReplayTapes rest stored
  let empty := originalEarlyReplayPart .saveEmpty
  have save := empty.run (host := originalEarlyReplayProgram h) rfl emptyGraph (originalEarlyReplayBoundary::live) second rfl
    (originalEarlyReplayAccept empty rfl emptyGraph (originalEarlyReplayGraphSafe ∅)) rfl
  change OriginalEarlyReplayRun (h := h) (originalEarlyReplayCfg h (some (.transfer .saveEmpty)) rest stored)
    ⟨some originalEarlyReplayActiveEntry,originalEarlyReplayInitial,
      Function.update (Function.update second 113 ([originalEarlyReplayBoundary]++emptyGraph.reverse++stored)) 0 live⟩ (emptyGraph.length+1) at save
  have storedEq : packed.reverse = [originalEarlyReplayBoundary]++emptyGraph.reverse++stored := by
    simp only [packed,originalEarlyReplayGraphFields,List.reverse_append,List.reverse_cons,List.reverse_nil,List.nil_append,List.append_assoc,
      List.cons_append,original,emptyGraph,stored]
  rw [← storedEq] at save
  simp only [second,originalEarlyReplaySetGraphs,originalEarlyReplaySetLive] at save
  have length : original.length+1+(emptyGraph.length+1) = packed.length := by
    simp only [packed,originalEarlyReplayGraphFields,List.length_append,List.length_cons,List.length_nil,original,emptyGraph]
    omega
  simpa only [length,originalEarlyReplayCfg] using originalEarlyReplayThen archive save

private noncomputable def originalEarlyReplayRunActive (h : ℕ) {input output : OriginalEarlyReplayWord} {time : ℕ}
    (native : TM2OutputsInTime (OriginalEarlyReplayActive h) input (some output) time) (graphs : OriginalEarlyReplayWord) :
    OriginalEarlyReplayRun (h := h) (originalEarlyReplayCfg h (some originalEarlyReplayActiveEntry) input graphs)
      (originalEarlyReplayCfg h (some (.transfer .restoreGraphs)) output graphs) time := by
  let extra := originalEarlyReplayTapes [] graphs
  have vacant (port : Fin 113) : extra (originalEarlyReplayActiveSlots port) = [] :=
    originalEarlyReplayVacant graphs _ port.isLt
  let after : OriginalEarlyReplayLabel := .transfer .restoreGraphs
  have enter := StackIndexEmbedding.mountedReturn_singleton originalEarlyReplayActiveSlots originalEarlyReplayActiveTag after extra vacant rfl
    (initList (OriginalEarlyReplayActive h) input) 0 input originalEarlyReplayActiveEntry originalEarlyReplayInitial rfl rfl (fun _ => rfl)
  have leave := StackIndexEmbedding.mountedReturn_singleton originalEarlyReplayActiveSlots originalEarlyReplayActiveTag after extra vacant rfl
    (haltList (OriginalEarlyReplayActive h) output) 0 output after originalEarlyReplayInitial rfl rfl (fun _ => rfl)
  have run := StackIndexEmbedding.mountedReturn_run originalEarlyReplayActiveSlots originalEarlyReplayActiveTag after extra
    (base := (OriginalEarlyReplayActive h).m) (host := originalEarlyReplayProgram h) (fun _ => rfl) native
  rw [enter,leave,show originalEarlyReplayActiveSlots 0 = 0 from rfl,originalEarlyReplaySetLive,originalEarlyReplaySetLive] at run
  exact run

private def originalEarlyReplayRestore (h : ℕ) (graphs live : OriginalEarlyReplayWord) :
    OriginalEarlyReplayRun (h := h) (originalEarlyReplayCfg h (some (.transfer .restoreGraphs)) live graphs.reverse)
      (originalEarlyReplayCfg h (some originalEarlyReplayCompletionEntry) (graphs++live) []) (graphs.length+1) := by
  let tapes := originalEarlyReplayTapes live graphs.reverse
  let part := originalEarlyReplayPart .restoreGraphs
  have run := part.runAll (host := originalEarlyReplayProgram h) rfl graphs.reverse tapes rfl rfl
  change OriginalEarlyReplayRun (h := h) (originalEarlyReplayCfg h (some (.transfer .restoreGraphs)) live graphs.reverse)
    ⟨some originalEarlyReplayCompletionEntry,originalEarlyReplayInitial,
      Function.update (Function.update tapes 0 (graphs.reverse.reverse++live)) 113 []⟩ (graphs.reverse.length+1) at run
  simpa only [tapes,List.reverse_reverse,List.length_reverse,originalEarlyReplayCfg,originalEarlyReplaySetLive,originalEarlyReplaySetGraphs] using run

private noncomputable def originalEarlyReplayRunCompletion (h : ℕ) {input output : OriginalEarlyReplayWord} {time : ℕ}
    (native : TM2OutputsInTime OriginalEarlyReplayCompletion input (some output) time) :
    OriginalEarlyReplayRun (h := h) (originalEarlyReplayCfg h (some originalEarlyReplayCompletionEntry) input [])
      (originalEarlyReplayCfg h none output []) (time+1) := by
  let extra := originalEarlyReplayTapes [] []
  have vacant (port : Fin 9) : extra (originalEarlyReplayCompletionSlots port) = [] := by
    apply originalEarlyReplayVacant
    change port.val < 113
    omega
  have enter := StackIndexEmbedding.mountedReturn_singleton originalEarlyReplayCompletionSlots originalEarlyReplayCompletionTag .finish extra vacant rfl
    (initList OriginalEarlyReplayCompletion input) 0 input originalEarlyReplayCompletionEntry originalEarlyReplayInitial rfl rfl (fun _ => rfl)
  have leave := StackIndexEmbedding.mountedReturn_singleton originalEarlyReplayCompletionSlots originalEarlyReplayCompletionTag .finish extra vacant rfl
    (haltList OriginalEarlyReplayCompletion output) 0 output .finish originalEarlyReplayInitial rfl rfl (fun _ => rfl)
  have run := StackIndexEmbedding.mountedReturn_run originalEarlyReplayCompletionSlots originalEarlyReplayCompletionTag .finish extra
    (base := OriginalEarlyReplayCompletion.m) (host := originalEarlyReplayProgram h) (fun _ => rfl) native
  rw [enter,leave,show originalEarlyReplayCompletionSlots 0 = 0 from rfl,originalEarlyReplaySetLive,originalEarlyReplaySetLive] at run
  have haltRun : OriginalEarlyReplayRun (h := h) (originalEarlyReplayCfg h (some .finish) output []) (originalEarlyReplayCfg h none output []) 1 :=
    ⟨⟨1,rfl⟩,le_rfl⟩
  exact originalEarlyReplayThen run haltRun

private noncomputable def originalEarlyReplayCompletionBound (h : ℕ) : Polynomial ℕ :=
  Polynomial.X+Polynomial.C (steinerFinTM2PushBound (OriginalEarlyReplayActive h))*steinerUnaryForestOriginalActiveReplayClock h

/-- Compose the active and completion clocks with the exact native transport bound. -/
noncomputable def steinerUnaryForestOriginalEarlyReplayClock (h : ℕ) : Polynomial ℕ :=
  steinerUnaryForestOriginalActiveReplayClock h+steinerUnaryForestOriginalEarlyCompletionClock.comp (originalEarlyReplayCompletionBound h)+
    Polynomial.C 2*Polynomial.X+Polynomial.C 2

private theorem originalEarlyReplayMonotone (p : Polynomial ℕ) : Monotone p.eval := by
  intro x y fits
  change p.eval x ≤ p.eval y
  rw [Polynomial.eval_eq_sum_range,Polynomial.eval_eq_sum_range]
  exact Finset.sum_le_sum fun _ _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left fits _)

set_option maxHeartbeats 1300000 in
private noncomputable def originalEarlyReplayCompose {n : ℕ} (h : ℕ) (G : Arcs (Fin n)) (live reply output : OriginalEarlyReplayWord)
    (active : TM2OutputsInTime (OriginalEarlyReplayActive h) live (some reply) ((steinerUnaryForestOriginalActiveReplayClock h).eval live.length))
    (complete : TM2OutputsInTime OriginalEarlyReplayCompletion (encodeSteinerForestOriginalEarlyCompletion G reply) (some output)
      (steinerUnaryForestOriginalEarlyCompletionClock.eval (encodeSteinerForestOriginalEarlyCompletion G reply).length)) :
    let input := encodeSteinerForestOriginalEarlyCompletion G live
    TM2OutputsInTime (OriginalEarlyReplayHost h) input (some output) ((steinerUnaryForestOriginalEarlyReplayClock h).eval input.length) := by
  intro input
  let graphs := originalEarlyReplayGraphFields G
  let framed := encodeSteinerForestOriginalEarlyCompletion G reply
  have archive := originalEarlyReplayArchive h G live
  have first := originalEarlyReplayRunActive h active graphs.reverse
  have restore := originalEarlyReplayRestore h graphs reply
  have same : framed = graphs++reply := originalEarlyReplayFramed G reply
  rw [← same] at restore
  have last := originalEarlyReplayRunCompletion h complete
  have run := originalEarlyReplayThen (originalEarlyReplayThen (originalEarlyReplayThen archive first) restore) last
  rw [originalEarlyReplaySingleton,originalEarlyReplaySingleton] at run
  have measure : input.length = graphs.length+live.length := by
    simp only [input,originalEarlyReplayFramed,graphs,List.length_append]
  have activeFits : (steinerUnaryForestOriginalActiveReplayClock h).eval live.length ≤
      (steinerUnaryForestOriginalActiveReplayClock h).eval input.length := originalEarlyReplayMonotone _ (by omega)
  have replyFits := steinerFinTM2OutputLength_le (OriginalEarlyReplayActive h) active
  have growth := Nat.mul_le_mul_left (steinerFinTM2PushBound (OriginalEarlyReplayActive h)) activeFits
  have frameFits : framed.length ≤ (originalEarlyReplayCompletionBound h).eval input.length := by
    simp only [same,List.length_append,originalEarlyReplayCompletionBound,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X]
    omega
  have clock : steinerUnaryForestOriginalEarlyCompletionClock.eval framed.length ≤
      steinerUnaryForestOriginalEarlyCompletionClock.eval ((originalEarlyReplayCompletionBound h).eval input.length) :=
    originalEarlyReplayMonotone _ frameFits
  refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
  change graphs.length+(steinerUnaryForestOriginalActiveReplayClock h).eval live.length+(graphs.length+1)+
    (steinerUnaryForestOriginalEarlyCompletionClock.eval framed.length+1) ≤ (steinerUnaryForestOriginalEarlyReplayClock h).eval input.length
  simp only [steinerUnaryForestOriginalEarlyReplayClock,Polynomial.eval_add,Polynomial.eval_comp,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X]
  omega

private def originalEarlyReplayStop (missed : Bool) : SteinerForestScheduledTierOutcome := if missed then .decided true else .finished
private def originalEarlyReplayShort (sampling : Bool) : SteinerForestScheduledTierOutcome := if sampling then .sampleShort else .decodeShort

private noncomputable def originalEarlyReplayFinishDecoded {n : ℕ} (G : Arcs (Fin n)) (h : ℕ) (samples : EarlyRoundSample G h)
    (past : List (Fin n × Fin n)) (prior : Arcs (Fin n)) (future : List (Fin n × Fin n)) :
    let out := earlyPersistentRoundReplayUntilMiss G h samples past prior future
    let reply := steinerForestOriginalActiveReplayAnswer (originalEarlyReplayStop out.missed) out.purchases out.pending
    let input := encodeSteinerForestOriginalEarlyCompletion G reply
    let output := steinerForestOriginalEarlyTraceWord (earlyPersistentRoundReplayFrom G h samples past (false,prior) future)
    TM2OutputsInTime OriginalEarlyReplayCompletion input (some output) (steinerUnaryForestOriginalEarlyCompletionClock.eval input.length) := by
  intro out reply input output
  have joined := earlyPersistentRoundReplayUntilMiss_eq G h samples past prior future
  change out.purchases++(if out.missed then List.replicate out.pending.length G else []) =
    earlyPersistentRoundReplayFrom G h samples past (false,prior) future at joined
  by_cases miss : out.missed = true
  · simp only [ite_eq_left miss] at joined
    have run := steinerUnaryForestOriginalEarlyCompletionMachine_run_fallback G (.decided true) out.purchases out.pending (by decide)
    change TM2OutputsInTime OriginalEarlyReplayCompletion
      (encodeSteinerForestOriginalEarlyCompletion G (steinerForestOriginalActiveReplayAnswer (.decided true) out.purchases out.pending))
      (some (steinerForestOriginalEarlyTraceWord (out.purchases++steinerForestOriginalFallbackPurchases G true out.pending))) _ at run
    rw [steinerForestOriginalFallbackPurchases_permanent,joined] at run
    simpa only [input,reply,output,originalEarlyReplayStop,ite_eq_left miss] using run
  · simp only [ite_eq_right miss,List.append_nil] at joined
    have empty : out.pending = [] := earlyPersistentRoundReplayUntilMiss_consumed G h samples past prior future
      (Bool.eq_false_of_not_eq_true miss)
    have run := steinerUnaryForestOriginalEarlyCompletionMachine_run_finished G out.purchases
    change TM2OutputsInTime OriginalEarlyReplayCompletion
      (encodeSteinerForestOriginalEarlyCompletion G (steinerForestOriginalActiveReplayAnswer .finished out.purchases []))
      (some (steinerForestOriginalEarlyTraceWord out.purchases)) _ at run
    have same : steinerForestOriginalEarlyTraceWord out.purchases = output := congrArg steinerForestOriginalEarlyTraceWord joined
    rw [same] at run
    simpa only [input,reply,originalEarlyReplayStop,ite_eq_right miss,empty] using run

/-- The native early replay with a decoded sample produces the original purchase at each successive prefix. -/
noncomputable def steinerUnaryForestOriginalEarlyReplayMachine_run_decoded {n : ℕ} (h : ℕ) (graph past : List (Fin n × Fin n))
    (tape : List Bool) (prior : Arcs (Fin n)) (future : List (Fin n × Fin n))
    (enough : steinerBitBudget graph.toFinset h ≤ tape.length) {decoded} (read : steinerForestOriginalReplaySeed h graph tape = some decoded) :
    let input := encodeSteinerForestOriginalEarlyReplay h graph past tape prior future
    let output := steinerForestOriginalEarlyTraceWord (earlyPersistentRoundReplayFrom graph.toFinset h decoded.1.1 past (false,prior) future)
    TM2OutputsInTime (OriginalEarlyReplayHost h) input (some output) ((steinerUnaryForestOriginalEarlyReplayClock h).eval input.length) := by
  intro input output
  let alive := encodeSteinerForestOriginalActiveReplay h graph past tape prior future
  let out := earlyPersistentRoundReplayUntilMiss graph.toFinset h decoded.1.1 past prior future
  let reply := steinerForestOriginalActiveReplayAnswer (originalEarlyReplayStop out.missed) out.purchases out.pending
  have first : TM2OutputsInTime (OriginalEarlyReplayActive h) alive (some reply)
      ((steinerUnaryForestOriginalActiveReplayClock h).eval alive.length) :=
    steinerUnaryForestOriginalActiveReplayMachine_run_decoded h graph past tape prior future enough read
  have last := originalEarlyReplayFinishDecoded graph.toFinset h decoded.1.1 past prior future
  exact originalEarlyReplayCompose h graph.toFinset alive reply output first last

/-- Either exhaustion branch emits exactly the exhausted-tape purchase graph for each new prefix. -/
noncomputable def steinerUnaryForestOriginalEarlyReplayMachine_run_exhausted {n : ℕ} (h : ℕ) (graph past : List (Fin n × Fin n))
    (tape : List Bool) (prior : Arcs (Fin n)) (demand : Fin n × Fin n) (future : List (Fin n × Fin n)) (sampling : Bool)
    (short : if sampling then tape.length < steinerBitBudget graph.toFinset h
      else steinerBitBudget graph.toFinset h ≤ tape.length ∧ steinerForestOriginalReplaySeed h graph tape = none) :
    let input := encodeSteinerForestOriginalEarlyReplay h graph past tape prior (demand::future)
    let output := steinerForestOriginalEarlyTraceWord (steinerForestOriginalFallbackPurchases graph.toFinset false (demand::future))
    TM2OutputsInTime (OriginalEarlyReplayHost h) input (some output) ((steinerUnaryForestOriginalEarlyReplayClock h).eval input.length) := by
  intro input output
  let alive := encodeSteinerForestOriginalActiveReplay h graph past tape prior (demand::future)
  let reason := originalEarlyReplayShort sampling
  let reply := steinerForestOriginalActiveReplayAnswer reason [] (demand::future)
  have first : TM2OutputsInTime (OriginalEarlyReplayActive h) alive (some reply) ((steinerUnaryForestOriginalActiveReplayClock h).eval alive.length) :=
    steinerUnaryForestOriginalActiveReplayMachine_run_exhausted h graph past tape prior demand future sampling short
  have notFinished : reason ≠ .finished := by cases sampling <;> decide
  have last : TM2OutputsInTime OriginalEarlyReplayCompletion (encodeSteinerForestOriginalEarlyCompletion graph.toFinset reply)
      (some output) (steinerUnaryForestOriginalEarlyCompletionClock.eval (encodeSteinerForestOriginalEarlyCompletion graph.toFinset reply).length) := by
    have run := steinerUnaryForestOriginalEarlyCompletionMachine_run_fallback graph.toFinset reason [] (demand::future) notFinished
    cases sampling <;> exact run
  exact originalEarlyReplayCompose h graph.toFinset alive reply output first last

/-- With an empty pending stream there are no new purchases and no sample is used. -/
noncomputable def steinerUnaryForestOriginalEarlyReplayMachine_run_empty {n : ℕ} (h : ℕ) (graph past : List (Fin n × Fin n))
    (tape : List Bool) (prior : Arcs (Fin n)) :
    let input := encodeSteinerForestOriginalEarlyReplay h graph past tape prior []
    TM2OutputsInTime (OriginalEarlyReplayHost h) input (some []) ((steinerUnaryForestOriginalEarlyReplayClock h).eval input.length) := by
  intro input
  let alive := encodeSteinerForestOriginalActiveReplay h graph past tape prior []
  let reply := steinerForestOriginalActiveReplayAnswer (n := n) .finished [] []
  have first : TM2OutputsInTime (OriginalEarlyReplayActive h) alive (some reply) ((steinerUnaryForestOriginalActiveReplayClock h).eval alive.length) :=
    steinerUnaryForestOriginalActiveReplayMachine_run_empty h graph past tape prior
  have last := steinerUnaryForestOriginalEarlyCompletionMachine_run_finished graph.toFinset []
  exact originalEarlyReplayCompose h graph.toFinset alive reply [] first last

/-- Run the original early purchase trace on every finite tape in polynomial time at fixed height. -/
noncomputable def steinerUnaryForestOriginalEarlyReplayMachine_run {n : ℕ} (h : ℕ) (graph past : List (Fin n × Fin n))
    (tape : List Bool) (prior : Arcs (Fin n)) (future : List (Fin n × Fin n)) :
    let input := encodeSteinerForestOriginalEarlyReplay h graph past tape prior future
    let output := steinerForestOriginalEarlyTraceWord (steinerForestOriginalEarlyReplayPurchases h graph past tape prior future)
    TM2OutputsInTime (OriginalEarlyReplayHost h) input (some output) ((steinerUnaryForestOriginalEarlyReplayClock h).eval input.length) := by
  cases future with
  | nil => exact steinerUnaryForestOriginalEarlyReplayMachine_run_empty h graph past tape prior
  | cons demand future =>
    dsimp only [steinerForestOriginalEarlyReplayPurchases]
    by_cases tooShort : tape.length < steinerBitBudget graph.toFinset h
    · rw [ite_eq_left tooShort]
      exact steinerUnaryForestOriginalEarlyReplayMachine_run_exhausted h graph past tape prior demand future true tooShort
    · rw [ite_eq_right tooShort]
      have enough := Nat.le_of_not_gt tooShort
      cases read : steinerForestOriginalReplaySeed h graph tape with
      | none => exact steinerUnaryForestOriginalEarlyReplayMachine_run_exhausted h graph past tape prior demand future false ⟨enough,read⟩
      | some decoded => exact steinerUnaryForestOriginalEarlyReplayMachine_run_decoded h graph past tape prior (demand::future) enough read

/-- Starting from an empty prefix, the decoded purchase trace agrees with the paper's early graph at every prefix. -/
theorem steinerForestOriginalEarlyReplayPurchases_prefixes {n : ℕ} (h : ℕ) (graph : List (Fin n × Fin n))
    (tape : List Bool) (future : List (Fin n × Fin n)) (enough : steinerBitBudget graph.toFinset h ≤ tape.length)
    {decoded} (read : steinerForestOriginalReplaySeed h graph tape = some decoded) :
    (∅ : Arcs (Fin n))::steinerForestOriginalEarlyReplayPurchases h graph [] tape ∅ future =
      future.inits.map (fun arrivals => earlyRoundedGraph graph.toFinset h arrivals decoded.1.1) := by
  cases future with
  | nil => simp [steinerForestOriginalEarlyReplayPurchases,earlyRoundedGraph_empty]
  | cons demand future =>
    dsimp only [steinerForestOriginalEarlyReplayPurchases]
    rw [ite_eq_right (Nat.not_lt.mpr enough),read]
    exact earlyPersistentRoundReplay_eq graph.toFinset h decoded.1.1 (demand::future)

/-- After exhaustion, the original early replay agrees at every prefix with the bounded-bit fallback rule. -/
theorem steinerForestOriginalEarlyReplayPurchases_exhausted_prefixes {n : ℕ} (h : ℕ) (graph : List (Fin n × Fin n))
    (tape : List Bool) (future : List (Fin n × Fin n)) (sampling : Bool)
    (short : if sampling then tape.length < steinerBitBudget graph.toFinset h
      else steinerBitBudget graph.toFinset h ≤ tape.length ∧ steinerForestOriginalReplaySeed h graph tape = none) :
    (∅ : Arcs (Fin n))::steinerForestOriginalEarlyReplayPurchases h graph [] tape ∅ future =
      (steinerFallbackPrefixScan graph.toFinset future).map Prod.fst := by
  have purchases : steinerForestOriginalEarlyReplayPurchases h graph [] tape ∅ future =
      steinerForestOriginalFallbackPurchases graph.toFinset false future := by
    cases future with
    | nil => rfl
    | cons demand future =>
      dsimp only [steinerForestOriginalEarlyReplayPurchases]
      cases sampling
      · obtain ⟨enough,read⟩ := short
        rw [ite_eq_right (Nat.not_lt.mpr enough),read]
      · have tooShort : tape.length < steinerBitBudget graph.toFinset h := short
        rw [ite_eq_left tooShort]
  rw [purchases,steinerForestOriginalFallbackPurchases_source]
  cases future <;> simp [steinerFallbackPrefixScan,List.scanl_cons,List.scanl_nil]

end OnlineReachabilityPreservers
