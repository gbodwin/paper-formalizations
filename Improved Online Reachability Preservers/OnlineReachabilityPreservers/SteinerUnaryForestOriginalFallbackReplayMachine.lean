import OnlineReachabilityPreservers.SteinerStackMountedReturn
import OnlineReachabilityPreservers.SteinerUnaryForestOriginalLastDemandMachine

/-! Replay the original graph purchases after seed exhaustion or a permanent miss. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev FallbackReplaySymbol := SteinerForestScheduledLegEndpointSymbol
private abbrev FallbackReplayWord := List FallbackReplaySymbol
private abbrev FallbackReplayCompare := steinerUnaryForestOriginalDemandNonselfMachine
private def fallbackReplayBoundary : FallbackReplaySymbol := Sum.inl ()
private abbrev fallbackReplayFlag := steinerForestOriginalDemandNonselfFlag
private def fallbackReplaySeen {V : Type*} [DecidableEq V] (seen : Bool) (arrival : V × V) : Bool :=
  seen || decide (arrival.1 ≠ arrival.2)

/-- Emit the purchases after each remaining arrival. A seen non-self demand is permanent. -/
def steinerForestOriginalFallbackPurchases {V : Type*} [DecidableEq V] (G : Arcs V) (seen : Bool)
    (arrivals : List (V × V)) : List (Arcs V) :=
  (arrivals.scanl fallbackReplaySeen seen).tail.map fun hasDemand => if hasDemand then G else ∅

private theorem fallbackReplayPurchases_cons {V : Type*} [DecidableEq V] (G : Arcs V) (seen : Bool)
    (arrival : V × V) (rest : List (V × V)) :
    steinerForestOriginalFallbackPurchases G seen (arrival::rest) =
      (if fallbackReplaySeen seen arrival then G else ∅)::
        steinerForestOriginalFallbackPurchases G (fallbackReplaySeen seen arrival) rest := by
  cases rest <;> simp [steinerForestOriginalFallbackPurchases,List.scanl_cons]

/-- From the initial state, this is the bounded-bit proof's exhausted-tape purchase trace after its empty prefix. -/
theorem steinerForestOriginalFallbackPurchases_source {V : Type*} [LinearOrder V] (G : Arcs V)
    (arrivals : List (V × V)) :
    steinerForestOriginalFallbackPurchases G false arrivals = (steinerFallbackPrefixScan G arrivals).tail.map Prod.fst := by
  rw [steinerFallbackPrefixScan,← List.map_tail,List.map_map]
  rfl

/-- After a permanent miss, emit the original graph for every later prefix. -/
theorem steinerForestOriginalFallbackPurchases_permanent {V : Type*} [DecidableEq V] (G : Arcs V)
    (arrivals : List (V × V)) :
    steinerForestOriginalFallbackPurchases G true arrivals = List.replicate arrivals.length G := by
  induction arrivals with
  | nil => rfl
  | cons arrival rest ih =>
    rw [fallbackReplayPurchases_cons]
    simp only [fallbackReplaySeen,Bool.true_or,ite_true,ih,List.length_cons]
    rfl

private def fallbackReplayArrivals {n : ℕ} (arrivals : List (Fin n × Fin n)) : FallbackReplayWord :=
  arrivals.flatMap steinerForestOriginalRoundArrivalWord

/-- Give the initial fallback flag, full graph, empty graph on the same vertices, and chronological arrivals. -/
def encodeSteinerForestOriginalFallbackReplay {n : ℕ} (G : Arcs (Fin n)) (seen : Bool) (arrivals : List (Fin n × Fin n)) :
    List SteinerForestScheduledLegEndpointSymbol :=
  fallbackReplayFlag seen::steinerForestCanonicalRoundGraphWord G++fallbackReplayBoundary::
    (steinerForestCanonicalRoundGraphWord (∅ : Arcs (Fin n))++fallbackReplayBoundary::fallbackReplayArrivals arrivals)

private def fallbackReplayGraphWord {n : ℕ} (G : Arcs (Fin n)) : FallbackReplayWord :=
  steinerForestCanonicalRoundGraphWord G++[fallbackReplayBoundary]

/-- Separate the exact graph word for each newly revealed prefix by the outer delimiter. -/
def steinerForestOriginalFallbackReplayAnswer {n : ℕ} (G : Arcs (Fin n)) (seen : Bool) (arrivals : List (Fin n × Fin n)) :
    List SteinerForestScheduledLegEndpointSymbol :=
  (steinerForestOriginalFallbackPurchases G seen arrivals).flatMap fallbackReplayGraphWord

private instance : DecidableEq SteinerForestRoundingJobLegSymbol :=
  inferInstanceAs (DecidableEq (Bool ⊕ (SteinerUnaryRoundingRowSymbol ⊕ SteinerSeedLowCellLookupSymbol)))
private instance : DecidableEq SteinerForestOriginalTierPacketSymbol :=
  inferInstanceAs (DecidableEq (Unit ⊕ (SteinerForestOriginalRankedTierSymbol ⊕ SteinerSeedLowCellLookupSymbol)))
private instance : DecidableEq SteinerForestScheduledJobChoiceSymbol :=
  inferInstanceAs (DecidableEq (Option SteinerForestScheduledTierOutcome ⊕ SteinerForestScheduledTierFrameSymbol))
private instance : DecidableEq SteinerGraphSeedStartSymbol :=
  inferInstanceAs (DecidableEq (Unit ⊕ (Bool ⊕ (Bool ⊕ Option Bool))))
private instance : Fintype FallbackReplaySymbol := FallbackReplayCompare.Γk₀Fin
private instance : Fintype FallbackReplayCompare.Λ := FallbackReplayCompare.ΛFin
private instance : Fintype FallbackReplayCompare.σ := FallbackReplayCompare.σFin

private inductive FallbackReplayLoad where
  | original | storeOriginal | emptyGraph | storeEmpty
  deriving DecidableEq

private instance : Fintype FallbackReplayLoad where
  elems := {.original,.storeOriginal,.emptyGraph,.storeEmpty}
  complete stage := by cases stage <;> decide

private inductive FallbackReplayLabel where
  | start | loadGraph (stage : FallbackReplayLoad) (seen : Bool)
  | next (seen : Bool) | compare (seen : Bool) (state : FallbackReplayCompare.Λ) | inspect (seen : Bool)
  | copy (seen : Bool) | restore (seen : Bool) | save (seen : Bool)
  | clearOriginal | clearEmpty | output
  deriving Fintype

private abbrev FallbackReplayRegister := Option FallbackReplaySymbol × FallbackReplayCompare.σ
private abbrev FallbackReplayCode := StackMachineTag.Program (Fin 6) FallbackReplaySymbol FallbackReplayLabel FallbackReplayRegister
private abbrev FallbackReplayTapes := Fin 6 → FallbackReplayWord

private def fallbackReplayRegister (mark : Option FallbackReplaySymbol) : FallbackReplayRegister :=
  (mark,FallbackReplayCompare.initialState)
private def fallbackReplayInitial := fallbackReplayRegister none
private def fallbackReplayNext (label : FallbackReplayLabel) : FallbackReplayCode :=
  load (fun _ => fallbackReplayInitial) (goto fun _ => label)
private def fallbackReplaySlots : Fin 2 ↪ Fin 6 := Fin.castLEEmb (by decide)

private def fallbackReplayTag (seen : Bool) : StackMachineTag FallbackReplaySymbol FallbackReplaySymbol
    FallbackReplayCompare.Λ FallbackReplayLabel FallbackReplayCompare.σ FallbackReplayRegister where
  writeSymbol := id
  readSymbol := some
  writeLabel := .compare seen
  writeRegister r := (none,r)
  readRegister := Prod.snd
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def fallbackReplayMove (source destination : Fin 6) (different : source ≠ destination)
    (delimiter : Option FallbackReplaySymbol) (repeatLabel : FallbackReplayLabel) (after : Option FallbackReplayLabel) :
    StackPrefixMove (Fin 6) FallbackReplaySymbol FallbackReplayLabel FallbackReplayRegister where
  source := source
  destination := destination
  apart := different
  delimiter := delimiter
  insert := []
  again := repeatLabel
  after := after
  initial := fallbackReplayInitial
  record := fallbackReplayRegister
  read := Prod.fst
  read_record _ := rfl

private def fallbackReplayLoading (seen : Bool) : FallbackReplayLoad →
    StackPrefixMove (Fin 6) FallbackReplaySymbol FallbackReplayLabel FallbackReplayRegister
  | .original => fallbackReplayMove 0 4 (by decide) (some fallbackReplayBoundary)
      (.loadGraph .original seen) (some (.loadGraph .storeOriginal seen))
  | .storeOriginal => fallbackReplayMove 4 2 (by decide) none
      (.loadGraph .storeOriginal seen) (some (.loadGraph .emptyGraph seen))
  | .emptyGraph => fallbackReplayMove 0 4 (by decide) (some fallbackReplayBoundary)
      (.loadGraph .emptyGraph seen) (some (.loadGraph .storeEmpty seen))
  | .storeEmpty => fallbackReplayMove 4 3 (by decide) none
      (.loadGraph .storeEmpty seen) (some (.next seen))

private def fallbackReplayGraphPort (seen : Bool) : Fin 6 := if seen then 2 else 3
private def fallbackReplayCopy (seen : Bool) : StackWordCopy (Fin 6) FallbackReplaySymbol FallbackReplayLabel FallbackReplayRegister where
  source := fallbackReplayGraphPort seen
  scratch := 4
  destination := 5
  source_scratch := by cases seen <;> decide
  source_destination := by cases seen <;> decide
  scratch_destination := by decide
  scan := .copy seen
  restore := .restore seen
  after := some (.save seen)
  initial := fallbackReplayInitial
  record := fallbackReplayRegister
  read := Prod.fst
  read_record _ := rfl

private def fallbackReplayDiscard (slot : Fin 6) (repeatLabel next : FallbackReplayLabel) : FallbackReplayCode :=
  pop slot (fun _ mark => fallbackReplayRegister mark) <|
    branch (fun r => r.1.isSome) (fallbackReplayNext repeatLabel) (fallbackReplayNext next)

private def fallbackReplayEmit := fallbackReplayMove 5 0 (by decide) none .output none
private def fallbackReplayIsTrue (r : FallbackReplayRegister) : Bool := decide (r.1 = some (fallbackReplayFlag true))

private def fallbackReplayProgram : FallbackReplayLabel → FallbackReplayCode
  | .start => pop 0 (fun _ mark => fallbackReplayRegister mark) <|
      branch fallbackReplayIsTrue (fallbackReplayNext (.loadGraph .original true)) (fallbackReplayNext (.loadGraph .original false))
  | .loadGraph stage seen => (fallbackReplayLoading seen stage).code
  | .next seen => peek 0 (fun _ mark => fallbackReplayRegister mark) <|
      branch (fun r => r.1.isSome) (fallbackReplayNext (.compare seen FallbackReplayCompare.main)) (fallbackReplayNext .clearOriginal)
  | .compare seen state => StackIndexEmbedding.statement fallbackReplaySlots
      ((fallbackReplayTag seen).returningStatement (.inspect seen) (FallbackReplayCompare.m state))
  | .inspect seen => pop 0 (fun _ mark => fallbackReplayRegister mark) <|
      branch (fun r => seen || fallbackReplayIsTrue r) (fallbackReplayNext (.copy true)) (fallbackReplayNext (.copy false))
  | .copy seen => (fallbackReplayCopy seen).scanCode
  | .restore seen => (fallbackReplayCopy seen).restorePart.code
  | .save seen => push 5 (fun _ => fallbackReplayBoundary) (fallbackReplayNext (.next seen))
  | .clearOriginal => fallbackReplayDiscard 2 .clearOriginal .clearEmpty
  | .clearEmpty => fallbackReplayDiscard 3 .clearEmpty .output
  | .output => fallbackReplayEmit.code

/-- The native fallback replay reads each revealed demand and emits the purchases in order. -/
abbrev steinerUnaryForestOriginalFallbackReplayMachine : FinTM2 where
  K := Fin 6
  k₀ := 0
  k₁ := 0
  Γ _ := FallbackReplaySymbol
  Λ := FallbackReplayLabel
  σ := FallbackReplayRegister
  m := fallbackReplayProgram
  main := .start
  initialState := fallbackReplayInitial

private abbrev FallbackReplayHost := steinerUnaryForestOriginalFallbackReplayMachine

private def fallbackReplayTapes (live original emptyGraph scratch archive : FallbackReplayWord) : FallbackReplayTapes :=
  Function.update (Function.update (Function.update (Function.update (Function.update (fun _ => []) 5 archive)
    4 scratch) 3 emptyGraph) 2 original) 0 live

private def fallbackReplayCfg (label : Option FallbackReplayLabel) (live original emptyGraph scratch archive : FallbackReplayWord) :
    FallbackReplayHost.Cfg :=
  ⟨label,fallbackReplayInitial,fallbackReplayTapes live original emptyGraph scratch archive⟩

private abbrev FallbackReplayRun (a b : FallbackReplayHost.Cfg) (time : ℕ) :=
  EvalsToInTime FallbackReplayHost.step a (some b) time
private def fallbackReplayTick {a b : FallbackReplayHost.Cfg} (step : FallbackReplayHost.step a = some b) :
    FallbackReplayRun a b 1 := ⟨⟨1,step⟩,le_rfl⟩
private def fallbackReplayThen {a b c : FallbackReplayHost.Cfg} {x y : ℕ}
    (first : FallbackReplayRun a b x) (second : FallbackReplayRun b c y) : FallbackReplayRun a c (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ first second

private theorem fallbackReplaySingleton (label : Option FallbackReplayLabel) (live : FallbackReplayWord) :
    fallbackReplayCfg label live [] [] [] [] = ⟨label,fallbackReplayInitial,fun slot => if slot = 0 then live else []⟩ := by
  apply congrArg (TM2.Cfg.mk label fallbackReplayInitial)
  simp only [fallbackReplayTapes,Function.update_eq_self]
  exact funext fun slot => Function.update_apply (fun _ : Fin 6 => []) 0 live slot

private theorem fallbackReplayLive (a b c d e : FallbackReplayWord) : fallbackReplayTapes a b c d e 0 = a := Function.update_self ..
private theorem fallbackReplaySetLive (a b c d e next : FallbackReplayWord) :
    Function.update (fallbackReplayTapes a b c d e) 0 next = fallbackReplayTapes next b c d e := Function.update_idem ..
private theorem fallbackReplayReadOriginal (a b c d e : FallbackReplayWord) : fallbackReplayTapes a b c d e 2 = b := by
  simp [fallbackReplayTapes,show (2 : Fin 6) ≠ 0 by decide]
private theorem fallbackReplayReadEmpty (a b c d e : FallbackReplayWord) : fallbackReplayTapes a b c d e 3 = c := by
  simp [fallbackReplayTapes,show (3 : Fin 6) ≠ 0 by decide,show (3 : Fin 6) ≠ 2 by decide]
private theorem fallbackReplayReadScratch (a b c d e : FallbackReplayWord) : fallbackReplayTapes a b c d e 4 = d := by
  simp [fallbackReplayTapes,show (4 : Fin 6) ≠ 0 by decide,show (4 : Fin 6) ≠ 2 by decide,show (4 : Fin 6) ≠ 3 by decide]
private theorem fallbackReplayReadArchive (a b c d e : FallbackReplayWord) : fallbackReplayTapes a b c d e 5 = e := by
  simp [fallbackReplayTapes,show (5 : Fin 6) ≠ 0 by decide,show (5 : Fin 6) ≠ 2 by decide,show (5 : Fin 6) ≠ 3 by decide,
    show (5 : Fin 6) ≠ 4 by decide]
private theorem fallbackReplaySetOriginal (a b c d e next : FallbackReplayWord) :
    Function.update (fallbackReplayTapes a b c d e) 2 next = fallbackReplayTapes a next c d e := by
  funext slot
  fin_cases slot <;> rfl
private theorem fallbackReplaySetEmpty (a b c d e next : FallbackReplayWord) :
    Function.update (fallbackReplayTapes a b c d e) 3 next = fallbackReplayTapes a b next d e := by
  funext slot
  fin_cases slot <;> rfl
private theorem fallbackReplaySetScratch (a b c d e next : FallbackReplayWord) :
    Function.update (fallbackReplayTapes a b c d e) 4 next = fallbackReplayTapes a b c next e := by
  funext slot
  fin_cases slot <;> rfl
private theorem fallbackReplaySetArchive (a b c d e next : FallbackReplayWord) :
    Function.update (fallbackReplayTapes a b c d e) 5 next = fallbackReplayTapes a b c d next := by
  funext slot
  fin_cases slot <;> rfl

private theorem fallbackReplayGraph_safe {n : ℕ} (G : Arcs (Fin n)) :
    fallbackReplayBoundary ∉ steinerForestCanonicalRoundGraphWord G := by
  intro member
  simp only [steinerForestCanonicalRoundGraphWord,List.mem_cons,List.mem_map] at member
  rcases member with equal | ⟨_,_,equal⟩ <;> cases equal

private theorem fallbackReplayFlagTest (seen : Bool) :
    fallbackReplayIsTrue (fallbackReplayRegister (some (fallbackReplayFlag seen))) = seen := by
  cases seen <;> decide

private def fallbackReplayReadFlag (seen : Bool) (rest : FallbackReplayWord) :
    FallbackReplayRun (fallbackReplayCfg (some .start) (fallbackReplayFlag seen::rest) [] [] [] [])
      (fallbackReplayCfg (some (.loadGraph .original seen)) rest [] [] [] []) 1 := by
  apply fallbackReplayTick
  change some (TM2.stepAux (fallbackReplayProgram .start) fallbackReplayInitial
    (fallbackReplayTapes (fallbackReplayFlag seen::rest) [] [] [] [])) = _
  simp only [fallbackReplayProgram,TM2.stepAux,fallbackReplayLive,List.head?_cons,List.tail_cons,fallbackReplayFlagTest,
    fallbackReplaySetLive]
  cases seen <;> rfl

private def fallbackReplayLoadOriginal (seen : Bool) (word rest : FallbackReplayWord)
    (safe : fallbackReplayBoundary ∉ word) :
    FallbackReplayRun (fallbackReplayCfg (some (.loadGraph .original seen))
      (word++fallbackReplayBoundary::rest) [] [] [] [])
      (fallbackReplayCfg (some (.loadGraph .emptyGraph seen)) rest word [] [] []) (2*word.length+2) := by
  let tapes := fallbackReplayTapes (word++fallbackReplayBoundary::rest) [] [] [] []
  let split := fallbackReplayLoading seen .original
  let restore := fallbackReplayLoading seen .storeOriginal
  have keep : ∀ token ∈ word, split.accept (some token) = true := by
    intro token member
    change decide (some token ≠ some fallbackReplayBoundary) = true
    exact decide_eq_true (fun eq => safe (Option.some.inj eq ▸ member))
  have scan := split.run (host := fallbackReplayProgram) rfl word (fallbackReplayBoundary::rest) tapes rfl keep rfl
  change FallbackReplayRun (fallbackReplayCfg (some (.loadGraph .original seen))
    (word++fallbackReplayBoundary::rest) [] [] [] [])
    ⟨some (.loadGraph .storeOriginal seen),fallbackReplayInitial,
      Function.update (Function.update tapes 4 (word.reverse++[])) 0 rest⟩ (word.length+1) at scan
  simp only [tapes,List.append_nil,fallbackReplaySetScratch,fallbackReplaySetLive] at scan
  let backed := fallbackReplayTapes rest [] [] word.reverse []
  have emit := restore.runAll (host := fallbackReplayProgram) rfl word.reverse backed rfl rfl
  change FallbackReplayRun (fallbackReplayCfg (some (.loadGraph .storeOriginal seen)) rest [] [] word.reverse [])
    ⟨some (.loadGraph .emptyGraph seen),fallbackReplayInitial,
      Function.update (Function.update backed 2 (word.reverse.reverse++[])) 4 []⟩ (word.reverse.length+1) at emit
  simp only [backed,List.append_nil,List.reverse_reverse,List.length_reverse,fallbackReplaySetOriginal,fallbackReplaySetScratch] at emit
  simpa only [fallbackReplayCfg,show word.length+1+(word.length+1) = 2*word.length+2 from by omega] using
    fallbackReplayThen scan emit

private def fallbackReplayLoadEmpty (seen : Bool) (word rest original : FallbackReplayWord)
    (safe : fallbackReplayBoundary ∉ word) :
    FallbackReplayRun (fallbackReplayCfg (some (.loadGraph .emptyGraph seen))
      (word++fallbackReplayBoundary::rest) original [] [] [])
      (fallbackReplayCfg (some (.next seen)) rest original word [] []) (2*word.length+2) := by
  let tapes := fallbackReplayTapes (word++fallbackReplayBoundary::rest) original [] [] []
  let split := fallbackReplayLoading seen .emptyGraph
  let restore := fallbackReplayLoading seen .storeEmpty
  have keep : ∀ token ∈ word, split.accept (some token) = true := by
    intro token member
    change decide (some token ≠ some fallbackReplayBoundary) = true
    exact decide_eq_true (fun eq => safe (Option.some.inj eq ▸ member))
  have scan := split.run (host := fallbackReplayProgram) rfl word (fallbackReplayBoundary::rest) tapes rfl keep rfl
  change FallbackReplayRun (fallbackReplayCfg (some (.loadGraph .emptyGraph seen))
    (word++fallbackReplayBoundary::rest) original [] [] [])
    ⟨some (.loadGraph .storeEmpty seen),fallbackReplayInitial,
      Function.update (Function.update tapes 4 (word.reverse++[])) 0 rest⟩ (word.length+1) at scan
  simp only [tapes,List.append_nil,fallbackReplaySetScratch,fallbackReplaySetLive] at scan
  let backed := fallbackReplayTapes rest original [] word.reverse []
  have emit := restore.runAll (host := fallbackReplayProgram) rfl word.reverse backed rfl rfl
  change FallbackReplayRun (fallbackReplayCfg (some (.loadGraph .storeEmpty seen)) rest original [] word.reverse [])
    ⟨some (.next seen),fallbackReplayInitial,
      Function.update (Function.update backed 3 (word.reverse.reverse++[])) 4 []⟩ (word.reverse.length+1) at emit
  simp only [backed,List.append_nil,List.reverse_reverse,List.length_reverse,fallbackReplaySetEmpty,fallbackReplaySetScratch] at emit
  simpa only [fallbackReplayCfg,show word.length+1+(word.length+1) = 2*word.length+2 from by omega] using
    fallbackReplayThen scan emit

private def fallbackReplayInitialize {n : ℕ} (G : Arcs (Fin n)) (seen : Bool) (arrivals : List (Fin n × Fin n)) :
    let original := steinerForestCanonicalRoundGraphWord G
    let emptyGraph := steinerForestCanonicalRoundGraphWord (∅ : Arcs (Fin n))
    FallbackReplayRun (fallbackReplayCfg (some .start) (encodeSteinerForestOriginalFallbackReplay G seen arrivals) [] [] [] [])
      (fallbackReplayCfg (some (.next seen)) (fallbackReplayArrivals arrivals) original emptyGraph [] [])
      (1+(2*original.length+2)+(2*emptyGraph.length+2)) := by
  intro original emptyGraph
  let remaining := fallbackReplayArrivals arrivals
  let rest := emptyGraph++fallbackReplayBoundary::remaining
  have flag := fallbackReplayReadFlag seen (original++fallbackReplayBoundary::rest)
  have loadOriginal := fallbackReplayLoadOriginal seen original rest (fallbackReplayGraph_safe G)
  have loadEmpty := fallbackReplayLoadEmpty seen emptyGraph remaining original (fallbackReplayGraph_safe ∅)
  exact fallbackReplayThen (fallbackReplayThen flag loadOriginal) loadEmpty

private def fallbackReplayReady (seen : Bool) (remaining original emptyGraph archive : FallbackReplayWord)
    (nonempty : remaining ≠ []) :
    FallbackReplayRun (fallbackReplayCfg (some (.next seen)) remaining original emptyGraph [] archive)
      (fallbackReplayCfg (some (.compare seen FallbackReplayCompare.main)) remaining original emptyGraph [] archive) 1 := by
  cases remaining with
  | nil => exact (nonempty rfl).elim
  | cons mark rest =>
    apply fallbackReplayTick
    change some (TM2.stepAux (fallbackReplayProgram (.next seen)) fallbackReplayInitial
      (fallbackReplayTapes (mark::rest) original emptyGraph [] archive)) = _
    simp only [fallbackReplayProgram,TM2.stepAux,fallbackReplayLive,List.head?_cons]
    rfl

private def fallbackReplayAtEnd (seen : Bool) (original emptyGraph archive : FallbackReplayWord) :
    FallbackReplayRun (fallbackReplayCfg (some (.next seen)) [] original emptyGraph [] archive)
      (fallbackReplayCfg (some .clearOriginal) [] original emptyGraph [] archive) 1 := by
  apply fallbackReplayTick
  change some (TM2.stepAux (fallbackReplayProgram (.next seen)) fallbackReplayInitial
    (fallbackReplayTapes [] original emptyGraph [] archive)) = _
  simp only [fallbackReplayProgram,TM2.stepAux,fallbackReplayLive,List.head?_nil]
  rfl

private noncomputable def fallbackReplayCompareRun (seen : Bool) (original emptyGraph archive : FallbackReplayWord)
    {input output : FallbackReplayWord} {time : ℕ}
    (native : TM2OutputsInTime FallbackReplayCompare input (some output) time) :
    FallbackReplayRun (fallbackReplayCfg (some (.compare seen FallbackReplayCompare.main)) input original emptyGraph [] archive)
      (fallbackReplayCfg (some (.inspect seen)) output original emptyGraph [] archive) time := by
  let extra := fallbackReplayTapes [] original emptyGraph [] archive
  have vacant (slot : Fin 2) : extra (fallbackReplaySlots slot) = [] := by
    fin_cases slot <;> rfl
  let tag := fallbackReplayTag seen
  have begin := StackIndexEmbedding.mountedReturn_singleton fallbackReplaySlots tag (.inspect seen) extra vacant rfl
    (initList FallbackReplayCompare input) 0 input (.compare seen FallbackReplayCompare.main) fallbackReplayInitial rfl rfl (fun _ => rfl)
  have finish := StackIndexEmbedding.mountedReturn_singleton fallbackReplaySlots tag (.inspect seen) extra vacant rfl
    (haltList FallbackReplayCompare output) 0 output (.inspect seen) fallbackReplayInitial rfl rfl (fun _ => rfl)
  have run := StackIndexEmbedding.mountedReturn_run fallbackReplaySlots tag (.inspect seen) extra
    (base := FallbackReplayCompare.m) (host := fallbackReplayProgram) (fun _ => rfl) native
  rw [begin,finish,show fallbackReplaySlots 0 = 0 from rfl,fallbackReplaySetLive,fallbackReplaySetLive] at run
  exact run

private def fallbackReplayChoose (seen new : Bool) (rest original emptyGraph archive : FallbackReplayWord) :
    FallbackReplayRun (fallbackReplayCfg (some (.inspect seen)) (fallbackReplayFlag new::rest) original emptyGraph [] archive)
      (fallbackReplayCfg (some (.copy (seen || new))) rest original emptyGraph [] archive) 1 := by
  apply fallbackReplayTick
  change some (TM2.stepAux (fallbackReplayProgram (.inspect seen)) fallbackReplayInitial
    (fallbackReplayTapes (fallbackReplayFlag new::rest) original emptyGraph [] archive)) = _
  simp only [fallbackReplayProgram,TM2.stepAux,fallbackReplayLive,List.head?_cons,List.tail_cons,fallbackReplayFlagTest,
    fallbackReplaySetLive]
  cases seen <;> cases new <;> rfl

private def fallbackReplayCopyRun (seen : Bool) (rest original emptyGraph archive : FallbackReplayWord) :
    let word := if seen then original else emptyGraph
    FallbackReplayRun (fallbackReplayCfg (some (.copy seen)) rest original emptyGraph [] archive)
      (fallbackReplayCfg (some (.save seen)) rest original emptyGraph [] (word.reverse++archive)) (2*word.length+2) := by
  intro word
  let tapes := fallbackReplayTapes rest original emptyGraph [] archive
  have graph : tapes (fallbackReplayCopy seen).source = word := by
    cases seen
    · exact fallbackReplayReadEmpty ..
    · exact fallbackReplayReadOriginal ..
  have run := (fallbackReplayCopy seen).run (host := fallbackReplayProgram) rfl rfl word tapes graph (fallbackReplayReadScratch ..)
  change FallbackReplayRun (fallbackReplayCfg (some (.copy seen)) rest original emptyGraph [] archive)
    ⟨some (.save seen),fallbackReplayInitial,Function.update tapes 5 (word.reverse++tapes 5)⟩ (2*word.length+2) at run
  simpa only [tapes,fallbackReplayReadArchive,fallbackReplaySetArchive,fallbackReplayCfg] using run

private def fallbackReplayStore (seen : Bool) (rest original emptyGraph archive : FallbackReplayWord) :
    FallbackReplayRun (fallbackReplayCfg (some (.save seen)) rest original emptyGraph [] archive)
      (fallbackReplayCfg (some (.next seen)) rest original emptyGraph [] (fallbackReplayBoundary::archive)) 1 := by
  apply fallbackReplayTick
  change some (TM2.stepAux (fallbackReplayProgram (.save seen)) fallbackReplayInitial
    (fallbackReplayTapes rest original emptyGraph [] archive)) = _
  rw [fallbackReplayProgram,TM2.stepAux,fallbackReplayReadArchive,fallbackReplaySetArchive]
  rfl

private def fallbackReplayClearOriginal (word emptyGraph archive : FallbackReplayWord) :
    FallbackReplayRun (fallbackReplayCfg (some .clearOriginal) [] word emptyGraph [] archive)
      (fallbackReplayCfg (some .clearEmpty) [] [] emptyGraph [] archive) (word.length+1) := by
  induction word with
  | nil =>
    apply fallbackReplayTick
    change some (TM2.stepAux (fallbackReplayProgram .clearOriginal) fallbackReplayInitial
      (fallbackReplayTapes [] [] emptyGraph [] archive)) = _
    simp only [fallbackReplayProgram,fallbackReplayDiscard,TM2.stepAux,fallbackReplayReadOriginal,List.head?_nil,List.tail_nil,
      fallbackReplaySetOriginal]
    rfl
  | cons mark word ih =>
    have one : FallbackReplayRun (fallbackReplayCfg (some .clearOriginal) [] (mark::word) emptyGraph [] archive)
        (fallbackReplayCfg (some .clearOriginal) [] word emptyGraph [] archive) 1 := by
      apply fallbackReplayTick
      change some (TM2.stepAux (fallbackReplayProgram .clearOriginal) fallbackReplayInitial
        (fallbackReplayTapes [] (mark::word) emptyGraph [] archive)) = _
      simp only [fallbackReplayProgram,fallbackReplayDiscard,TM2.stepAux,fallbackReplayReadOriginal,List.head?_cons,List.tail_cons,
        fallbackReplaySetOriginal]
      rfl
    simpa only [List.length_cons,Nat.add_comm 1] using fallbackReplayThen one ih

private def fallbackReplayClearEmpty (word archive : FallbackReplayWord) :
    FallbackReplayRun (fallbackReplayCfg (some .clearEmpty) [] [] word [] archive)
      (fallbackReplayCfg (some .output) [] [] [] [] archive) (word.length+1) := by
  induction word with
  | nil =>
    apply fallbackReplayTick
    change some (TM2.stepAux (fallbackReplayProgram .clearEmpty) fallbackReplayInitial
      (fallbackReplayTapes [] [] [] [] archive)) = _
    simp only [fallbackReplayProgram,fallbackReplayDiscard,TM2.stepAux,fallbackReplayReadEmpty,List.head?_nil,List.tail_nil,
      fallbackReplaySetEmpty]
    rfl
  | cons mark word ih =>
    have one : FallbackReplayRun (fallbackReplayCfg (some .clearEmpty) [] [] (mark::word) [] archive)
        (fallbackReplayCfg (some .clearEmpty) [] [] word [] archive) 1 := by
      apply fallbackReplayTick
      change some (TM2.stepAux (fallbackReplayProgram .clearEmpty) fallbackReplayInitial
        (fallbackReplayTapes [] [] (mark::word) [] archive)) = _
      simp only [fallbackReplayProgram,fallbackReplayDiscard,TM2.stepAux,fallbackReplayReadEmpty,List.head?_cons,List.tail_cons,
        fallbackReplaySetEmpty]
      rfl
    simpa only [List.length_cons,Nat.add_comm 1] using fallbackReplayThen one ih

private def fallbackReplayFinish (original emptyGraph archive : FallbackReplayWord) :
    FallbackReplayRun (fallbackReplayCfg (some .clearOriginal) [] original emptyGraph [] archive)
      (fallbackReplayCfg none archive.reverse [] [] [] []) (original.length+1+(emptyGraph.length+1)+(archive.length+1)) := by
  let tapes := fallbackReplayTapes [] [] [] [] archive
  have step := fallbackReplayEmit.runAll (host := fallbackReplayProgram) rfl archive tapes (fallbackReplayReadArchive ..) rfl
  change FallbackReplayRun (fallbackReplayCfg (some .output) [] [] [] [] archive)
    ⟨none,fallbackReplayInitial,Function.update (Function.update tapes 0 (archive.reverse++[])) 5 []⟩ (archive.length+1) at step
  simp only [tapes,List.append_nil,fallbackReplaySetLive,fallbackReplaySetArchive] at step
  exact fallbackReplayThen (fallbackReplayThen (fallbackReplayClearOriginal original emptyGraph archive)
    (fallbackReplayClearEmpty emptyGraph archive)) step

private theorem fallbackReplayAnswer_cons {n : ℕ} (G : Arcs (Fin n)) (seen : Bool) (demand : Fin n × Fin n)
    (rest : List (Fin n × Fin n)) :
    let next := fallbackReplaySeen seen demand
    let graph := if next then G else ∅
    steinerForestOriginalFallbackReplayAnswer G seen (demand::rest) =
      steinerForestCanonicalRoundGraphWord graph++fallbackReplayBoundary::steinerForestOriginalFallbackReplayAnswer G next rest := by
  simp only [steinerForestOriginalFallbackReplayAnswer,fallbackReplayPurchases_cons,List.flatMap_cons,
    fallbackReplayGraphWord,List.append_assoc,List.singleton_append]

private theorem fallbackReplayArrivalCount {n : ℕ} (arrivals : List (Fin n × Fin n)) :
    arrivals.length ≤ (fallbackReplayArrivals arrivals).length := by
  induction arrivals with
  | nil => rfl
  | cons demand rest ih =>
    simp only [fallbackReplayArrivals,List.flatMap_cons,List.length_append,List.length_cons,
      steinerForestOriginalRoundArrivalWord_length] at *
    omega

private theorem fallbackReplaySelected_le {n : ℕ} (G : Arcs (Fin n)) (X : ℕ) (seen : Bool)
    (original : (steinerForestCanonicalRoundGraphWord G).length ≤ X)
    (empty : (steinerForestCanonicalRoundGraphWord (∅ : Arcs (Fin n))).length ≤ X) :
    (steinerForestCanonicalRoundGraphWord (if seen then G else ∅)).length ≤ X := by
  cases seen
  · exact empty
  · exact original

private theorem fallbackReplayAnswerLength {n : ℕ} (G : Arcs (Fin n)) (X : ℕ)
    (original : (steinerForestCanonicalRoundGraphWord G).length ≤ X)
    (empty : (steinerForestCanonicalRoundGraphWord (∅ : Arcs (Fin n))).length ≤ X)
    (seen : Bool) (arrivals : List (Fin n × Fin n)) :
    (steinerForestOriginalFallbackReplayAnswer G seen arrivals).length ≤ (X+1)*arrivals.length := by
  induction arrivals generalizing seen with
  | nil => simp [steinerForestOriginalFallbackReplayAnswer,steinerForestOriginalFallbackPurchases]
  | cons demand rest ih =>
    have chosen := fallbackReplaySelected_le G X (fallbackReplaySeen seen demand) original empty
    have tail := ih (fallbackReplaySeen seen demand)
    simp only [fallbackReplayAnswer_cons,List.length_append,List.length_cons,Nat.mul_succ]
    omega

private def fallbackReplayWithin {a b : FallbackReplayHost.Cfg} {x y : ℕ} (run : FallbackReplayRun a b x) (bound : x ≤ y) :
    FallbackReplayRun a b y := ⟨run.toEvalsTo,run.steps_le_m.trans bound⟩

private noncomputable def fallbackReplayOne {n : ℕ} (G : Arcs (Fin n)) (seen : Bool) (demand : Fin n × Fin n)
    (rest : List (Fin n × Fin n)) (archive : FallbackReplayWord) :
    let original := steinerForestCanonicalRoundGraphWord G
    let emptyGraph := steinerForestCanonicalRoundGraphWord (∅ : Arcs (Fin n))
    let next := fallbackReplaySeen seen demand
    let remaining := fallbackReplayArrivals rest
    let input := steinerForestOriginalRoundArrivalWord demand++remaining
    let word := steinerForestCanonicalRoundGraphWord (if next then G else ∅)
    FallbackReplayRun (fallbackReplayCfg (some (.next seen)) input original emptyGraph [] archive)
      (fallbackReplayCfg (some (.next next)) remaining original emptyGraph [] (fallbackReplayBoundary::(word.reverse++archive)))
      (steinerUnaryForestOriginalDemandNonselfClock.eval input.length+2*word.length+5) := by
  intro original emptyGraph next remaining input word
  have length := steinerForestOriginalRoundArrivalWord_length demand
  have nonempty : input ≠ [] := by
    intro empty
    have zero := congrArg List.length empty
    simp only [input,List.length_append,List.length_nil,length] at zero
    omega
  have ready := fallbackReplayReady seen input original emptyGraph archive nonempty
  have compare := fallbackReplayCompareRun seen original emptyGraph archive
    (steinerUnaryForestOriginalDemandNonselfMachine_run demand remaining)
  have choose := fallbackReplayChoose seen (decide (demand.1 ≠ demand.2)) remaining original emptyGraph archive
  change FallbackReplayRun (fallbackReplayCfg (some (.inspect seen))
      (fallbackReplayFlag (decide (demand.1 ≠ demand.2))::remaining) original emptyGraph [] archive)
    (fallbackReplayCfg (some (.copy next)) remaining original emptyGraph [] archive) 1 at choose
  have copy := fallbackReplayCopyRun next remaining original emptyGraph archive
  have selected : (if next then original else emptyGraph) = word := by
    dsimp only [original,emptyGraph,word]
    cases next <;> rfl
  rw [selected] at copy
  have store := fallbackReplayStore next remaining original emptyGraph (word.reverse++archive)
  have run := fallbackReplayThen (fallbackReplayThen (fallbackReplayThen (fallbackReplayThen ready compare) choose) copy) store
  have clock : 1+steinerUnaryForestOriginalDemandNonselfClock.eval input.length+1+(2*word.length+2)+1 =
      steinerUnaryForestOriginalDemandNonselfClock.eval input.length+2*word.length+5 := by omega
  rwa [clock] at run

private noncomputable def fallbackReplayLoop {n : ℕ} (G : Arcs (Fin n)) (X : ℕ)
    (originalFits : (steinerForestCanonicalRoundGraphWord G).length ≤ X)
    (emptyFits : (steinerForestCanonicalRoundGraphWord (∅ : Arcs (Fin n))).length ≤ X)
    (seen : Bool) (arrivals : List (Fin n × Fin n)) (archive : FallbackReplayWord)
    (arrivalsFit : (fallbackReplayArrivals arrivals).length ≤ X) :
    let original := steinerForestCanonicalRoundGraphWord G
    let emptyGraph := steinerForestCanonicalRoundGraphWord (∅ : Arcs (Fin n))
    let fresh := steinerForestOriginalFallbackReplayAnswer G seen arrivals
    FallbackReplayRun (fallbackReplayCfg (some (.next seen)) (fallbackReplayArrivals arrivals) original emptyGraph [] archive)
      (fallbackReplayCfg (some .clearOriginal) [] original emptyGraph [] (fresh.reverse++archive))
      ((4*X+5)*arrivals.length+1) := by
  induction arrivals generalizing seen archive with
  | nil =>
    simp only [fallbackReplayArrivals,List.flatMap_nil,steinerForestOriginalFallbackReplayAnswer,
      steinerForestOriginalFallbackPurchases,List.scanl_nil,List.tail_cons,List.map_nil,List.reverse_nil,List.nil_append,
      List.length_nil,Nat.mul_zero,Nat.zero_add]
    exact fallbackReplayAtEnd seen _ _ archive
  | cons demand rest ih =>
    let next := fallbackReplaySeen seen demand
    let word := steinerForestCanonicalRoundGraphWord (if next then G else ∅)
    let saved := fallbackReplayBoundary::(word.reverse++archive)
    have one := fallbackReplayOne G seen demand rest archive
    have fits : (fallbackReplayArrivals rest).length ≤ X := by
      simp only [fallbackReplayArrivals,List.flatMap_cons,List.length_append] at arrivalsFit ⊢
      omega
    have tail := ih next saved fits
    have run := fallbackReplayThen one tail
    have archiveEq : (steinerForestOriginalFallbackReplayAnswer G seen (demand::rest)).reverse++archive =
        (steinerForestOriginalFallbackReplayAnswer G next rest).reverse++saved := by
      simp only [fallbackReplayAnswer_cons,next,saved,word,List.reverse_append,List.reverse_cons,List.append_assoc,
        List.nil_append,List.cons_append]
    dsimp only
    rw [archiveEq]
    refine fallbackReplayWithin run ?_
    have chosen := fallbackReplaySelected_le G X next originalFits emptyFits
    change word.length ≤ X at chosen
    change steinerUnaryForestOriginalDemandNonselfClock.eval (fallbackReplayArrivals (demand::rest)).length+2*word.length+5+
      ((4*X+5)*rest.length+1) ≤ (4*X+5)*(demand::rest).length+1
    simp only [steinerUnaryForestOriginalDemandNonselfClock,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X,
      List.length_cons,Nat.mul_succ]
    omega

/-- A uniform quadratic clock accounts for each native endpoint comparison and each returned graph word. -/
noncomputable def steinerUnaryForestOriginalFallbackReplayClock : Polynomial ℕ :=
  Polynomial.C 5*Polynomial.X^2+Polynomial.C 9*Polynomial.X+Polynomial.C 9

set_option maxHeartbeats 1600000 in
/-- The native replay buys exactly the source graphs after exhaustion, and returns the original graph after a permanent miss. -/
noncomputable def steinerUnaryForestOriginalFallbackReplayMachine_run {n : ℕ} (G : Arcs (Fin n)) (seen : Bool)
    (arrivals : List (Fin n × Fin n)) :
    let input := encodeSteinerForestOriginalFallbackReplay G seen arrivals
    let output := steinerForestOriginalFallbackReplayAnswer G seen arrivals
    TM2OutputsInTime FallbackReplayHost input (some output) (steinerUnaryForestOriginalFallbackReplayClock.eval input.length) := by
  intro input output
  let GWord := steinerForestCanonicalRoundGraphWord G
  let emptyWord := steinerForestCanonicalRoundGraphWord (∅ : Arcs (Fin n))
  let X := input.length
  have length : X = GWord.length+emptyWord.length+(fallbackReplayArrivals arrivals).length+3 := by
    simp only [X,input,encodeSteinerForestOriginalFallbackReplay,List.length_cons,List.length_append,GWord,emptyWord]
    omega
  have graphFits : GWord.length ≤ X := by omega
  have emptyFits : emptyWord.length ≤ X := by omega
  have arrivalsFit : (fallbackReplayArrivals arrivals).length ≤ X := by omega
  have count := (fallbackReplayArrivalCount arrivals).trans arrivalsFit
  have setup := fallbackReplayInitialize G seen arrivals
  have loop := fallbackReplayLoop G X graphFits emptyFits seen arrivals [] arrivalsFit
  simp only [List.append_nil] at loop
  have finish := fallbackReplayFinish GWord emptyWord output.reverse
  rw [List.reverse_reverse,List.length_reverse] at finish
  have run := fallbackReplayThen (fallbackReplayThen setup loop) finish
  rw [fallbackReplaySingleton,fallbackReplaySingleton] at run
  have size := fallbackReplayAnswerLength G X graphFits emptyFits seen arrivals
  have iterations : (4*X+5)*arrivals.length ≤ (4*X+5)*X := Nat.mul_le_mul_left _ count
  have outputBound := size.trans (Nat.mul_le_mul_left (X+1) count)
  refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
  change 1+(2*GWord.length+2)+(2*emptyWord.length+2)+((4*X+5)*arrivals.length+1)+
      (GWord.length+1+(emptyWord.length+1)+(output.length+1)) ≤ steinerUnaryForestOriginalFallbackReplayClock.eval X
  simp only [steinerUnaryForestOriginalFallbackReplayClock,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,
    Polynomial.eval_C,Polynomial.eval_X]
  nlinarith only [length,iterations,show output.length ≤ (X+1)*X from outputBound]

end OnlineReachabilityPreservers
