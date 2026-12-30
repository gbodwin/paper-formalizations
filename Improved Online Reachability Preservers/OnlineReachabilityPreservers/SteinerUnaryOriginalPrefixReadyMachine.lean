import OnlineReachabilityPreservers.SteinerUnaryOriginalPrefixPrepareMachine
import OnlineReachabilityPreservers.SteinerUnaryForestOriginalEarlyTraceLastMachine

/-! Run the early phase and prepare the actual raw inputs of the late phase. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing

private abbrev PrefixReadyOld := SteinerForestScheduledLegEndpointSymbol
private abbrev PrefixReadyNew := SteinerGraphSeedStartSymbol
private abbrev PrefixReadySymbol := PrefixReadyOld ⊕ PrefixReadyNew
private abbrev PrefixReadyPorts := Fin (119+8)
private abbrev PrefixReadyTapes := PrefixReadyPorts → List PrefixReadySymbol
private abbrev PrefixReadyEarly (height : ℕ) := steinerUnaryForestOriginalRoutedEarlyReplayMachine height
private abbrev PrefixReadyAdapt := steinerUnaryOriginalPrefixPrepareMachine
private abbrev PrefixReadySelect := steinerUnaryForestOriginalEarlyTraceLastMachine

private instance : Fintype PrefixReadySymbol := PrefixReadyAdapt.Γk₀Fin
private instance : Fintype (PrefixReadyEarly 0).Λ := (PrefixReadyEarly 0).ΛFin
private instance : Fintype (PrefixReadyEarly 0).σ := (PrefixReadyEarly 0).σFin
private instance : Fintype PrefixReadyAdapt.Λ := PrefixReadyAdapt.ΛFin
private instance : Fintype PrefixReadyAdapt.σ := PrefixReadyAdapt.σFin
private instance : Fintype PrefixReadySelect.Λ := PrefixReadySelect.ΛFin
private instance : Fintype PrefixReadySelect.σ := PrefixReadySelect.σFin

private inductive PrefixReadyLabel where
  | early (label : (PrefixReadyEarly 0).Λ)
  | adapt (label : PrefixReadyAdapt.Λ)
  | select (label : PrefixReadySelect.Λ)
  | done
  deriving Fintype

private abbrev PrefixReadyRegister := (PrefixReadyEarly 0).σ × PrefixReadyAdapt.σ × PrefixReadySelect.σ
private abbrev PrefixReadyProgram := StackMachineTag.Program PrefixReadyPorts PrefixReadySymbol PrefixReadyLabel PrefixReadyRegister
private def prefixReadyInitial : PrefixReadyRegister :=
  ((PrefixReadyEarly 0).initialState,PrefixReadyAdapt.initialState,PrefixReadySelect.initialState)

private def prefixReadyEarlySlots : Fin 119 ↪ PrefixReadyPorts := Fin.castAddEmb 8
private def prefixReadyAdaptSlots : Fin 7 ↪ PrefixReadyPorts where
  toFun := ![114,117,119,120,121,122,123]
  inj' := by
    intro a b same
    fin_cases a <;> fin_cases b <;> first | rfl | contradiction
private def prefixReadySelectSlots : Fin 4 ↪ PrefixReadyPorts where
  toFun := ![0,124,125,126]
  inj' := by
    intro a b same
    fin_cases a <;> fin_cases b <;> first | rfl | contradiction

private def prefixReadyEarlyTag : StackMachineTag PrefixReadyOld PrefixReadySymbol (PrefixReadyEarly 0).Λ
    PrefixReadyLabel (PrefixReadyEarly 0).σ PrefixReadyRegister where
  writeSymbol := Sum.inl
  readSymbol := Sum.getLeft?
  writeRegister r := (r,prefixReadyInitial.2)
  readRegister := Prod.fst
  writeLabel := .early
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def prefixReadyAdaptTag : StackMachineTag PrefixReadySymbol PrefixReadySymbol PrefixReadyAdapt.Λ
    PrefixReadyLabel PrefixReadyAdapt.σ PrefixReadyRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister r := (prefixReadyInitial.1,r,prefixReadyInitial.2.2)
  readRegister r := r.2.1
  writeLabel := .adapt
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def prefixReadySelectTag : StackMachineTag PrefixReadyOld PrefixReadySymbol PrefixReadySelect.Λ
    PrefixReadyLabel PrefixReadySelect.σ PrefixReadyRegister where
  writeSymbol := Sum.inl
  readSymbol := Sum.getLeft?
  writeRegister r := (prefixReadyInitial.1,prefixReadyInitial.2.1,r)
  readRegister r := r.2.2
  writeLabel := .select
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def prefixReadyProgram (height : ℕ) : PrefixReadyLabel → PrefixReadyProgram
  | .early label => StackIndexEmbedding.statement prefixReadyEarlySlots
      (prefixReadyEarlyTag.returningStatement (.adapt PrefixReadyAdapt.main) ((PrefixReadyEarly height).m label))
  | .adapt label => StackIndexEmbedding.statement prefixReadyAdaptSlots
      (prefixReadyAdaptTag.returningStatement (.select PrefixReadySelect.main) (PrefixReadyAdapt.m label))
  | .select label => StackIndexEmbedding.statement prefixReadySelectSlots
      (prefixReadySelectTag.returningStatement .done (PrefixReadySelect.m label))
  | .done => TM2.Stmt.halt

/-- From one original input, run the early replay, translate its actual archives, and select its final graph. -/
abbrev steinerUnaryOriginalPrefixReadyMachine (height : ℕ) : FinTM2 where
  K := PrefixReadyPorts
  k₀ := 0
  k₁ := 126
  Γ _ := PrefixReadySymbol
  Λ := PrefixReadyLabel
  σ := PrefixReadyRegister
  main := .early (PrefixReadyEarly height).main
  initialState := prefixReadyInitial
  m := prefixReadyProgram height

private abbrev PrefixReadyHost := steinerUnaryOriginalPrefixReadyMachine
private abbrev PrefixReadyRun {height : ℕ} (first last : (PrefixReadyHost height).Cfg) (ticks : ℕ) :=
  EvalsToInTime (PrefixReadyHost height).step first (some last) ticks
private def prefixReadyCfg (height : ℕ) (label : Option PrefixReadyLabel) (tapes : PrefixReadyTapes) :
    (PrefixReadyHost height).Cfg :=
  ⟨label,prefixReadyInitial,tapes⟩
private def prefixReadyEarlyTapes (low : Fin 119 → List PrefixReadyOld) : PrefixReadyTapes :=
  Fin.addCases (fun i => (low i).map Sum.inl) (fun _ => [])
private noncomputable def prefixReadyAdaptTapes (ambient : PrefixReadyTapes) (adapted : PrefixReadyAdapt.Cfg) : PrefixReadyTapes :=
  StackIndexEmbedding.tapesAt prefixReadyAdaptSlots adapted.stk ambient
private noncomputable def prefixReadySelectTapes (ambient : PrefixReadyTapes) (selected : PrefixReadySelect.Cfg) : PrefixReadyTapes :=
  StackIndexEmbedding.tapesAt prefixReadySelectSlots (fun i => (selected.stk i).map Sum.inl) ambient

/-- The early graph, complete raw input, and the retained late queue come from their native subroutines. -/
noncomputable def steinerUnaryOriginalPrefixReadyHalted {n : ℕ} (height : ℕ)
    (graph arrivals : List (Fin n × Fin n)) (tape : List Bool) : (PrefixReadyHost height).Cfg :=
  let early := steinerForestOriginalRoutedEarlyReplayTapes height graph arrivals tape
  let purchases := steinerForestOriginalRoutedEarlyPurchases height graph arrivals tape
  let adapted := steinerUnaryOriginalPrefixPrepareHalted (early 117) (steinerOriginalPrefixFrontier arrivals)
    (encodeSteinerUnaryGraphSeedStart graph tape) (encodeSteinerUnaryCutRowStream ((distinctNonselfTrace arrivals).drop (steinerEarlyCutoff n)))
  let selected := steinerUnaryForestOriginalEarlyTraceLastHalted
    (steinerForestOriginalEarlyTraceWord purchases) (steinerForestOriginalEarlyTraceWord purchases.dropLast).reverse.tail
    (steinerForestOriginalEarlyLastPacket purchases)
  prefixReadyCfg height none (prefixReadySelectTapes (prefixReadyAdaptTapes (prefixReadyEarlyTapes early) adapted) selected)

private def prefixReadyThen {height : ℕ} {first middle last : (PrefixReadyHost height).Cfg} {x y : ℕ}
    (before : PrefixReadyRun first middle x) (after : PrefixReadyRun middle last y) : PrefixReadyRun first last (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ before after

private theorem prefixReadyTapes_same {K : Type} [DecidableEq K] (slots : K ↪ PrefixReadyPorts)
    (new : K → List PrefixReadySymbol) (old : PrefixReadyTapes) (same : ∀ i, new i=old (slots i)) :
    StackIndexEmbedding.tapesAt slots new old=old := by
  funext p
  by_cases mapped : ∃ i,slots i=p
  · obtain ⟨i,rfl⟩ := mapped
    rw [StackIndexEmbedding.tapesAt_image,same]
  · exact StackIndexEmbedding.tapesAt_extra slots new old (fun i eq => mapped ⟨i,eq⟩)

private theorem prefixReadyEarlyMount_tapes (low : Fin 119 → List PrefixReadyOld) :
    StackIndexEmbedding.tapesAt prefixReadyEarlySlots (fun i => (low i).map Sum.inl) (fun _ => [])=prefixReadyEarlyTapes low := by
  funext port
  refine Fin.addCases (m := 119) (n := 8) ?_ ?_ port
  · intro i
    change StackIndexEmbedding.tapesAt prefixReadyEarlySlots (fun i => (low i).map Sum.inl) (fun _ => [])
      (prefixReadyEarlySlots i)=_
    rw [StackIndexEmbedding.tapesAt_image]
    simp only [prefixReadyEarlyTapes,Fin.addCases_left]
  · intro i
    rw [StackIndexEmbedding.tapesAt_extra]
    · simp only [prefixReadyEarlyTapes,Fin.addCases_right]
    · intro j same
      have val := congrArg Fin.val same
      change j.val=119+i.val at val
      omega

private theorem prefixReadyInit (height : ℕ) (input : List PrefixReadyOld) :
    prefixReadyEarlyTapes (initList (PrefixReadyEarly height) input).stk=(initList (PrefixReadyHost height) (input.map Sum.inl)).stk := by
  funext port
  refine Fin.addCases (m := 119) (n := 8) ?_ ?_ port
  · intro i
    by_cases first : i=0
    · subst i
      rfl
    · have absent : Fin.castAdd 8 i≠(0 : PrefixReadyPorts) :=
        fun same => first (Fin.ext (congrArg (Fin.val : PrefixReadyPorts → ℕ) same))
      simp only [prefixReadyEarlyTapes,Fin.addCases_left,initList,dite_eq_right first,dite_eq_right absent,List.map_nil]
  · intro i
    have absent : Fin.natAdd 119 i≠(0 : PrefixReadyPorts) := by
      intro h
      have v := congrArg Fin.val h
      change 119+i.val=0 at v
      omega
    simp only [prefixReadyEarlyTapes,Fin.addCases_right,initList,dite_eq_right absent]

/-- The clock pays for early replay and three uses of its returned archive sizes. -/
noncomputable def steinerUnaryOriginalPrefixReadyClock (height : ℕ) : Polynomial ℕ :=
  let early := steinerUnaryForestOriginalRoutedEarlyReplayClock height
  let writes := steinerFinTM2PushBound (PrefixReadyEarly height)
  early+Polynomial.C 11*(Polynomial.C writes*early)+Polynomial.C 3*Polynomial.X+Polynomial.C 13

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
/-- Mount the actual early replay and both archive readers in one native run whose clock depends only on input length. -/
noncomputable def steinerUnaryOriginalPrefixReadyMachine_run {n : ℕ} (height : ℕ) (graph arrivals : List (Fin n × Fin n))
    (tape : List Bool) :
    let input := encodeSteinerForestOriginalReplayContextSetup graph tape arrivals
    PrefixReadyRun (initList (PrefixReadyHost height) (input.map Sum.inl))
      (steinerUnaryOriginalPrefixReadyHalted height graph arrivals tape)
      ((steinerUnaryOriginalPrefixReadyClock height).eval input.length) := by
  intro input
  let E := PrefixReadyEarly height
  let low := steinerForestOriginalRoutedEarlyReplayTapes height graph arrivals tape
  let graphs := steinerForestOriginalRoutedEarlyPurchases height graph arrivals tape
  let raw := encodeSteinerUnaryGraphSeedStart graph tape
  let late := (distinctNonselfTrace arrivals).drop (steinerEarlyCutoff n)
  let queue := encodeSteinerUnaryCutRowStream late
  let frontier := steinerOriginalPrefixFrontier arrivals
  let transcript := steinerForestOriginalEarlyTraceWord graphs
  let oldArchive := (steinerForestOriginalEarlyTraceWord graphs.dropLast).reverse.tail
  let earlyStart := initList E input
  let earlyFinal : E.Cfg := ⟨none,E.initialState,low⟩
  let firstBudget := (steinerUnaryForestOriginalRoutedEarlyReplayClock height).eval input.length
  let readBudget := steinerUnaryOriginalPrefixPrepareClock.eval ((low 114).length+(low 117).length)
  have earlyRun := steinerUnaryForestOriginalRoutedEarlyReplayMachine_run height graph arrivals tape
  change EvalsToInTime E.step earlyStart (some earlyFinal) firstBudget at earlyRun
  let afterEarly := prefixReadyEarlyTapes low
  let toAdapt := PrefixReadyLabel.adapt PrefixReadyAdapt.main
  let mountEarly := StackIndexEmbedding.mountedReturn prefixReadyEarlySlots prefixReadyEarlyTag toAdapt (fun _ => [])
  have mountedEarly := StackIndexEmbedding.mountedReturn_run prefixReadyEarlySlots prefixReadyEarlyTag toAdapt (fun _ => [])
    (base := E.m) (host := prefixReadyProgram height) (fun _ => rfl) earlyRun
  change PrefixReadyRun (mountEarly earlyStart) (mountEarly earlyFinal) firstBudget at mountedEarly
  have enterEarly : mountEarly earlyStart=initList (PrefixReadyHost height) (input.map Sum.inl) := by
    apply congrArg (fun t : PrefixReadyTapes => (⟨some (.early E.main),prefixReadyInitial,t⟩ : (PrefixReadyHost height).Cfg))
    exact (prefixReadyEarlyMount_tapes earlyStart.stk).trans (prefixReadyInit height input)
  have leaveEarly : mountEarly earlyFinal=prefixReadyCfg height (some toAdapt) afterEarly := by
    apply congrArg (fun t : PrefixReadyTapes => (⟨some toAdapt,prefixReadyInitial,t⟩ : (PrefixReadyHost height).Cfg))
    exact prefixReadyEarlyMount_tapes low
  rw [enterEarly,leaveEarly] at mountedEarly
  let adaptStart := steinerUnaryOriginalPrefixPrepareStart (low 114) (low 117)
  let adaptFinal := steinerUnaryOriginalPrefixPrepareHalted (low 117) frontier raw queue
  let afterAdapt := prefixReadyAdaptTapes afterEarly adaptFinal
  let toSelect := PrefixReadyLabel.select PrefixReadySelect.main
  let mountAdapt := StackIndexEmbedding.mountedReturn prefixReadyAdaptSlots prefixReadyAdaptTag toSelect afterEarly
  have adaptRun := steinerUnaryOriginalPrefixPrepareMachine_run height graph arrivals tape
  change EvalsToInTime PrefixReadyAdapt.step adaptStart (some adaptFinal) readBudget at adaptRun
  have mountedAdapt := StackIndexEmbedding.mountedReturn_run prefixReadyAdaptSlots prefixReadyAdaptTag toSelect afterEarly
    (base := PrefixReadyAdapt.m) (host := prefixReadyProgram height) (fun _ => rfl) adaptRun
  change PrefixReadyRun (mountAdapt adaptStart) (mountAdapt adaptFinal) readBudget at mountedAdapt
  have enterAdapt : mountAdapt adaptStart=prefixReadyCfg height (some toAdapt) afterEarly := by
    apply congrArg (fun t : PrefixReadyTapes => (⟨some toAdapt,prefixReadyInitial,t⟩ : (PrefixReadyHost height).Cfg))
    change StackIndexEmbedding.tapesAt prefixReadyAdaptSlots (fun i => (adaptStart.stk i).map id) afterEarly=_
    simp only [List.map_id]
    apply prefixReadyTapes_same
    intro i
    fin_cases i <;> rfl
  have leaveAdapt : mountAdapt adaptFinal=prefixReadyCfg height (some toSelect) afterAdapt := by
    apply congrArg (fun t : PrefixReadyTapes => (⟨some toSelect,prefixReadyInitial,t⟩ : (PrefixReadyHost height).Cfg))
    change StackIndexEmbedding.tapesAt prefixReadyAdaptSlots (fun i => (adaptFinal.stk i).map id) afterEarly=_
    simp only [List.map_id,afterAdapt,prefixReadyAdaptTapes]
  rw [enterAdapt,leaveAdapt] at mountedAdapt
  let selectStart : PrefixReadySelect.Cfg := steinerUnaryForestOriginalEarlyTraceLastStart transcript
  let selectFinal := steinerUnaryForestOriginalEarlyTraceLastHalted transcript oldArchive (steinerForestOriginalEarlyLastPacket graphs)
  let afterSelect := prefixReadySelectTapes afterAdapt selectFinal
  let mountSelect := StackIndexEmbedding.mountedReturn prefixReadySelectSlots prefixReadySelectTag .done afterAdapt
  have selectRun := steinerUnaryForestOriginalEarlyTraceLastMachine_run graphs
  change EvalsToInTime PrefixReadySelect.step selectStart (some selectFinal) (3*transcript.length+4) at selectRun
  have mountedSelect := StackIndexEmbedding.mountedReturn_run prefixReadySelectSlots prefixReadySelectTag .done afterAdapt
    (base := PrefixReadySelect.m) (host := prefixReadyProgram height) (fun _ => rfl) selectRun
  change PrefixReadyRun (mountSelect selectStart) (mountSelect selectFinal) (3*transcript.length+4) at mountedSelect
  have enterSelect : mountSelect selectStart=prefixReadyCfg height (some toSelect) afterAdapt := by
    apply congrArg (fun t : PrefixReadyTapes => (⟨some toSelect,prefixReadyInitial,t⟩ : (PrefixReadyHost height).Cfg))
    change StackIndexEmbedding.tapesAt prefixReadySelectSlots (fun i => (selectStart.stk i).map Sum.inl) afterAdapt=_
    apply prefixReadyTapes_same
    intro i
    have separate (j : Fin 7) : prefixReadyAdaptSlots j≠prefixReadySelectSlots i := by
      fin_cases j <;> fin_cases i <;> decide
    change (selectStart.stk i).map Sum.inl =
      StackIndexEmbedding.tapesAt prefixReadyAdaptSlots adaptFinal.stk afterEarly (prefixReadySelectSlots i)
    rw [StackIndexEmbedding.tapesAt_extra _ _ _ separate]
    fin_cases i
    · exact congrArg (List.map (Sum.inl : PrefixReadyOld → PrefixReadySymbol))
        (steinerOriginalPrefixEarlyArchives height graph arrivals tape).1.symm
    · rfl
    · rfl
    · rfl
  have leaveSelect : mountSelect selectFinal=prefixReadyCfg height (some .done) afterSelect := rfl
  rw [enterSelect,leaveSelect] at mountedSelect
  have halt : PrefixReadyRun (prefixReadyCfg height (some .done) afterSelect)
      (steinerUnaryOriginalPrefixReadyHalted height graph arrivals tape) 1 := ⟨⟨1,rfl⟩,le_rfl⟩
  have all := prefixReadyThen (prefixReadyThen (prefixReadyThen mountedEarly mountedAdapt) mountedSelect) halt
  refine ⟨all.toEvalsTo,all.steps_le_m.trans ?_⟩
  let writeBound := steinerFinTM2PushBound E
  have lengthOf (slot : Fin 119) :
      (low slot).length≤(earlyStart.stk slot).length+writeBound*firstBudget :=
    steinerFinTM2FrameLength_le E earlyRun slot
  have originals : (low 114).length≤writeBound*firstBudget := by simpa only [show earlyStart.stk 114=[] from rfl,List.length_nil,zero_add] using lengthOf 114
  have pending : (low 117).length≤writeBound*firstBudget := by simpa only [show earlyStart.stk 117=[] from rfl,List.length_nil,zero_add] using lengthOf 117
  have result : transcript.length ≤ input.length+writeBound*firstBudget := by
    have contents : low 0=transcript := (steinerOriginalPrefixEarlyArchives height graph arrivals tape).1
    have size := lengthOf 0
    rw [contents,show earlyStart.stk 0=input from rfl] at size
    exact size
  have readCost : readBudget=4*((low 114).length+(low 117).length)+8 := by
    simp only [readBudget,steinerUnaryOriginalPrefixPrepareClock,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X]
  simp only [steinerUnaryOriginalPrefixReadyClock,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X]
  change firstBudget+readBudget+(3*transcript.length+4)+1≤firstBudget+11*(writeBound*firstBudget)+3*input.length+13
  omega

private theorem prefixReadySelectOutputApart (slot : Fin 4) :
    prefixReadySelectSlots slot≠122 ∧ prefixReadySelectSlots slot≠123 := by
  fin_cases slot <;> constructor <;> decide

/-- Inspect the original late input, late queue and final early graph at their actual tape ports. -/
theorem steinerUnaryOriginalPrefixReady_tapes {n : ℕ} (height : ℕ) (graph arrivals : List (Fin n × Fin n))
    (tape : List Bool) :
    let result := steinerUnaryOriginalPrefixReadyHalted height graph arrivals tape
    result.stk 122=(encodeSteinerUnaryGraphSeedStart graph tape).map Sum.inr ∧
    result.stk 123=(encodeSteinerUnaryCutRowStream ((distinctNonselfTrace arrivals).drop (steinerEarlyCutoff n))).map Sum.inr ∧
    result.stk 126=(steinerForestOriginalEarlyLastPacket (steinerForestOriginalRoutedEarlyPurchases height graph arrivals tape)).map Sum.inl := by
  intro result
  simp only [result,steinerUnaryOriginalPrefixReadyHalted,prefixReadyCfg,prefixReadySelectTapes,prefixReadyAdaptTapes]
  refine ⟨?_,?_,?_⟩
  · rw [StackIndexEmbedding.tapesAt_extra]
    · change StackIndexEmbedding.tapesAt prefixReadyAdaptSlots _ _ (prefixReadyAdaptSlots 5)=_
      rw [StackIndexEmbedding.tapesAt_image]
      rfl
    · intro j
      exact (prefixReadySelectOutputApart j).1
  · rw [StackIndexEmbedding.tapesAt_extra]
    · change StackIndexEmbedding.tapesAt prefixReadyAdaptSlots _ _ (prefixReadyAdaptSlots 6)=_
      rw [StackIndexEmbedding.tapesAt_image]
      rfl
    · intro j
      exact (prefixReadySelectOutputApart j).2
  · change StackIndexEmbedding.tapesAt prefixReadySelectSlots _ _ (prefixReadySelectSlots 3)=_
    rw [StackIndexEmbedding.tapesAt_image]
    rfl

end OnlineReachabilityPreservers
