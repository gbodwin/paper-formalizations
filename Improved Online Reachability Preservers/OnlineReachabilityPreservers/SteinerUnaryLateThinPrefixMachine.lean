import OnlineReachabilityPreservers.SteinerUnaryLateThinReplayMachine
import OnlineReachabilityPreservers.SteinerUnaryReverseCutRowsMachine

/-! Read a revealed late prefix and return its distinct thin requests in chronological order. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev LateThinPrefixSymbol := SteinerGraphSeedStartSymbol
private abbrev LateThinPrefixWord := List LateThinPrefixSymbol
private abbrev LateThinPrefixPorts := Fin (82+4)
private abbrev LateThinPrefixSelect (height : ℕ) := steinerUnaryLateThinReplayMachine height
private abbrev LateThinPrefixReverse := steinerUnaryReverseCutRowsMachine
private instance : Fintype LateThinPrefixSymbol := LateThinPrefixReverse.Γk₀Fin
private instance : DecidableEq LateThinPrefixSymbol :=
  inferInstanceAs (DecidableEq (Unit ⊕ (Bool ⊕ (Bool ⊕ Option Bool))))
private instance : Inhabited LateThinPrefixSymbol := ⟨Sum.inl ()⟩
private instance : Fintype (LateThinPrefixSelect 0).Λ := (LateThinPrefixSelect 0).ΛFin
private instance : Fintype (LateThinPrefixSelect 0).σ := (LateThinPrefixSelect 0).σFin
private instance : Fintype LateThinPrefixReverse.Λ := LateThinPrefixReverse.ΛFin
private instance : Fintype LateThinPrefixReverse.σ := LateThinPrefixReverse.σFin

private inductive LateThinPrefixLabel where
  | copy | restore | mark
  | select (state : (LateThinPrefixSelect 0).Λ)
  | reverseRows (state : LateThinPrefixReverse.Λ)
  | finish
  deriving Fintype

private abbrev LateThinPrefixRegister := Option LateThinPrefixSymbol × (LateThinPrefixSelect 0).σ × LateThinPrefixReverse.σ
private abbrev LateThinPrefixCode :=
  StackMachineTag.Program LateThinPrefixPorts LateThinPrefixSymbol LateThinPrefixLabel LateThinPrefixRegister
private def lateThinPrefixInitial : LateThinPrefixRegister :=
  (none,(LateThinPrefixSelect 0).initialState,LateThinPrefixReverse.initialState)
private def lateThinPrefixSeen (symbol : Option LateThinPrefixSymbol) : LateThinPrefixRegister :=
  (symbol,(LateThinPrefixSelect 0).initialState,LateThinPrefixReverse.initialState)
private def lateThinPrefixSelectSlots : Fin 82 ↪ LateThinPrefixPorts := Fin.castAddEmb 4
private def lateThinPrefixReverseSlots : Fin 3 ↪ LateThinPrefixPorts where
  toFun := ![73,84,85]
  inj' := by
    intro i j same
    fin_cases i <;> fin_cases j <;> first | rfl | contradiction

private def lateThinPrefixCopy :
    StackWordCopy LateThinPrefixPorts LateThinPrefixSymbol LateThinPrefixLabel LateThinPrefixRegister where
  source := 82
  scratch := 83
  destination := 80
  source_scratch := by decide
  source_destination := by decide
  scratch_destination := by decide
  scan := .copy
  restore := .restore
  after := some .mark
  initial := lateThinPrefixInitial
  record := lateThinPrefixSeen
  read := Prod.fst
  read_record _ := rfl

private def lateThinPrefixSelectTag : StackMachineTag LateThinPrefixSymbol LateThinPrefixSymbol
    (LateThinPrefixSelect 0).Λ LateThinPrefixLabel (LateThinPrefixSelect 0).σ LateThinPrefixRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister state := (none,state,LateThinPrefixReverse.initialState)
  readRegister := fun r => r.2.1
  writeLabel := .select
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def lateThinPrefixReverseTag : StackMachineTag LateThinPrefixSymbol LateThinPrefixSymbol
    LateThinPrefixReverse.Λ LateThinPrefixLabel LateThinPrefixReverse.σ LateThinPrefixRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister state := (none,(LateThinPrefixSelect 0).initialState,state)
  readRegister := fun r => r.2.2
  writeLabel := .reverseRows
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def lateThinPrefixReverseEntry : LateThinPrefixLabel := .reverseRows LateThinPrefixReverse.main
private def lateThinPrefixProgram (height : ℕ) : LateThinPrefixLabel → LateThinPrefixCode
  | .copy => lateThinPrefixCopy.scanCode
  | .restore => lateThinPrefixCopy.restorePart.code
  | .mark => push 80 (fun _ => steinerGraphSeedEarlyDivider) (goto fun _ => .select (LateThinPrefixSelect height).main)
  | .select state => StackIndexEmbedding.statement lateThinPrefixSelectSlots
      (lateThinPrefixSelectTag.returningStatement lateThinPrefixReverseEntry ((LateThinPrefixSelect height).m state))
  | .reverseRows state => StackIndexEmbedding.statement lateThinPrefixReverseSlots
      (lateThinPrefixReverseTag.returningStatement .finish (LateThinPrefixReverse.m state))
  | .finish => load (fun _ => lateThinPrefixInitial) halt

/-- Copy the one original input, run the exact selector and restore chronological row order. -/
abbrev steinerUnaryLateThinPrefixMachine (height : ℕ) : FinTM2 where
  K := LateThinPrefixPorts
  k₀ := 82
  k₁ := 85
  Γ _ := LateThinPrefixSymbol
  Λ := LateThinPrefixLabel
  σ := LateThinPrefixRegister
  main := .copy
  initialState := lateThinPrefixInitial
  m := lateThinPrefixProgram height

private abbrev LateThinPrefixHost := steinerUnaryLateThinPrefixMachine
private abbrev LateThinPrefixTapes := LateThinPrefixPorts → LateThinPrefixWord
private abbrev LateThinPrefixRun {height : ℕ} (first last : (LateThinPrefixHost height).Cfg) (ticks : ℕ) :=
  EvalsToInTime (LateThinPrefixHost height).step first (some last) ticks
private def lateThinPrefixBase (raw : LateThinPrefixWord) (low : Fin 82 → LateThinPrefixWord) : LateThinPrefixTapes :=
  Fin.addCases low (![raw,[],[],[]] : Fin 4 → LateThinPrefixWord)

/-- The original graph and finite tape stay on their tape throughout selection. -/
def steinerUnaryLateThinPrefixStart (height : ℕ) (raw queue : LateThinPrefixWord) : (LateThinPrefixHost height).Cfg :=
  ⟨some .copy,lateThinPrefixInitial,lateThinPrefixBase raw (steinerUnaryLateThinReplayStart height queue [] []).stk⟩

private noncomputable def lateThinPrefixSelectMounted (height : ℕ) (raw : LateThinPrefixWord)
    (state : (LateThinPrefixSelect height).Cfg) : (LateThinPrefixHost height).Cfg :=
  StackIndexEmbedding.mountedReturn lateThinPrefixSelectSlots lateThinPrefixSelectTag lateThinPrefixReverseEntry
    (lateThinPrefixBase raw (fun _ => [])) state

private theorem lateThinPrefixSelectMounted_tapes (height : ℕ) (raw : LateThinPrefixWord)
    (state : (LateThinPrefixSelect height).Cfg) :
    (lateThinPrefixSelectMounted height raw state).stk=lateThinPrefixBase raw state.stk := by
  change StackIndexEmbedding.tapesAt lateThinPrefixSelectSlots (fun i => (state.stk i).map id)
    (lateThinPrefixBase raw (fun _ => []))=_
  simp only [List.map_id]
  funext port
  refine Fin.addCases (m := 82) (n := 4) ?_ ?_ port
  · intro i
    change StackIndexEmbedding.tapesAt lateThinPrefixSelectSlots state.stk (lateThinPrefixBase raw (fun _ => []))
      (lateThinPrefixSelectSlots i)=_
    rw [StackIndexEmbedding.tapesAt_image]
    simp only [lateThinPrefixBase,Fin.addCases_left]
  · intro j
    rw [StackIndexEmbedding.tapesAt_extra]
    · simp only [lateThinPrefixBase,Fin.addCases_right]
    · intro i equal
      have h := congrArg (Fin.val : LateThinPrefixPorts→ℕ) equal
      change i.val=82+j.val at h
      omega

private noncomputable def lateThinPrefixReverseMounted (height : ℕ) (tapes : LateThinPrefixTapes)
    (state : LateThinPrefixReverse.Cfg) : (LateThinPrefixHost height).Cfg :=
  StackIndexEmbedding.mountedReturn lateThinPrefixReverseSlots lateThinPrefixReverseTag .finish tapes state
private theorem lateThinPrefixReverseMounted_tapes (height : ℕ) (tapes : LateThinPrefixTapes) (state : LateThinPrefixReverse.Cfg) :
    (lateThinPrefixReverseMounted height tapes state).stk=StackIndexEmbedding.tapesAt lateThinPrefixReverseSlots state.stk tapes := by
  change StackIndexEmbedding.tapesAt lateThinPrefixReverseSlots (fun i => (state.stk i).map id) tapes=_
  simp only [List.map_id]

/-- The output contains the selected rows, the unchanged original input, and the reusable seed archive. -/
noncomputable def steinerUnaryLateThinPrefixHalted (height : ℕ) (raw seed rows : LateThinPrefixWord) : (LateThinPrefixHost height).Cfg :=
  let selection := steinerUnaryLateThinReplayHalted height seed []
  ⟨none,lateThinPrefixInitial,Function.update (lateThinPrefixBase raw selection.stk) 85 rows⟩

private def lateThinPrefixThen {height : ℕ} {first middle last : (LateThinPrefixHost height).Cfg} {x y : ℕ}
    (before : LateThinPrefixRun first middle x) (after : LateThinPrefixRun middle last y) :
    LateThinPrefixRun first last (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ before after

private theorem lateThinPrefixCopyChart (height : ℕ) (raw queue seed : LateThinPrefixWord) :
    Function.update (lateThinPrefixBase raw (steinerUnaryLateThinReplayStart height queue [] []).stk) 80 seed=
      lateThinPrefixBase raw (steinerUnaryLateThinReplayStart height queue seed []).stk := by
  funext port
  refine Fin.addCases (m := 82) (n := 4) ?_ ?_ port
  · intro i
    refine Fin.addCases (m := 66) (n := 16) ?_ ?_ i
    · intro j
      rw [Function.update_of_ne]
      · have low (archived : LateThinPrefixWord) :
            (steinerUnaryLateThinReplayStart height queue archived []).stk (Fin.castAdd 16 j)=[] := by
          change Fin.addCases (m := 66) (n := 16) (motive := fun _ => LateThinPrefixWord)
            (fun _ : Fin 66 => []) _ (Fin.castAdd 16 j)=[]
          rw [Fin.addCases_left]
        simp only [lateThinPrefixBase,Fin.addCases_left,low]
      · intro h
        have val := congrArg (Fin.val : LateThinPrefixPorts→ℕ) h
        change j.val=80 at val
        omega
    · intro j
      fin_cases j <;> rfl
  · intro j
    fin_cases j <;> rfl

private noncomputable def lateThinPrefixInitialize (height : ℕ) (raw queue : LateThinPrefixWord) :
    LateThinPrefixRun (steinerUnaryLateThinPrefixStart height raw queue)
      (lateThinPrefixSelectMounted height raw (steinerUnaryLateThinReplayStart height queue
        (steinerGraphSeedEarlyDivider::raw.reverse) [])) (2*raw.length+3) := by
  let first := steinerUnaryLateThinPrefixStart height raw queue
  let staged := Function.update first.stk 80 raw.reverse
  let seed := steinerGraphSeedEarlyDivider::raw.reverse
  let ready := steinerUnaryLateThinReplayStart height queue seed []
  have copy := lateThinPrefixCopy.run (host := lateThinPrefixProgram height) rfl rfl raw first.stk rfl rfl
  change LateThinPrefixRun first ⟨some .mark,lateThinPrefixInitial,Function.update first.stk 80 (raw.reverse++[])⟩ _ at copy
  rw [List.append_nil] at copy
  have next : (lateThinPrefixSelectMounted height raw ready).stk=Function.update staged 80 seed := by
    rw [lateThinPrefixSelectMounted_tapes]
    change lateThinPrefixBase raw ready.stk=Function.update (Function.update first.stk 80 raw.reverse) 80 seed
    rw [Function.update_idem]
    exact (lateThinPrefixCopyChart height raw queue seed).symm
  have mark : LateThinPrefixRun ⟨some .mark,lateThinPrefixInitial,staged⟩ (lateThinPrefixSelectMounted height raw ready) 1 := by
    refine ⟨⟨1,?_⟩,le_rfl⟩
    change some (TM2.stepAux (lateThinPrefixProgram height .mark) lateThinPrefixInitial staged)=_
    unfold lateThinPrefixProgram
    simp only [TM2.stepAux,staged,Function.update_self]
    change (some ⟨some (.select (LateThinPrefixSelect height).main),lateThinPrefixInitial,Function.update staged 80 seed⟩ :
      Option (LateThinPrefixHost height).Cfg)=some (lateThinPrefixSelectMounted height raw ready)
    exact congrArg some (congrArg (TM2.Cfg.mk (some (LateThinPrefixLabel.select (LateThinPrefixSelect height).main))
      lateThinPrefixInitial) next.symm)
  simpa only [Nat.add_assoc] using lateThinPrefixThen copy mark

private theorem lateThinPrefixReverseEnd (height : ℕ) (raw seed old new : LateThinPrefixWord) :
    StackIndexEmbedding.tapesAt lateThinPrefixReverseSlots (haltList LateThinPrefixReverse new).stk
      (lateThinPrefixBase raw (steinerUnaryLateThinReplayHalted height seed old).stk)=
      (steinerUnaryLateThinPrefixHalted height raw seed new).stk := by
  funext port
  by_cases atPort : ∃ i, lateThinPrefixReverseSlots i=port
  · obtain ⟨i,rfl⟩ := atPort
    rw [StackIndexEmbedding.tapesAt_image]
    fin_cases i <;> rfl
  · rw [StackIndexEmbedding.tapesAt_extra _ _ _ (fun i eq => atPort ⟨i,eq⟩)]
    have away (i : Fin 3) : lateThinPrefixReverseSlots i≠port := fun eq => atPort ⟨i,eq⟩
    have notRows : port≠73 := (away 0).symm
    have notOutput : port≠85 := (away 2).symm
    change lateThinPrefixBase raw (steinerUnaryLateThinReplayHalted height seed old).stk port=
      Function.update (lateThinPrefixBase raw (steinerUnaryLateThinReplayHalted height seed []).stk) 85 new port
    rw [Function.update_of_ne notOutput]
    revert notRows
    refine Fin.addCases (m := 82) (n := 4) ?_ ?_ port
    · intro i
      refine Fin.addCases (m := 66) (n := 16) ?_ ?_ i
      · intro j _
        have low (seen : LateThinPrefixWord) :
            (steinerUnaryLateThinReplayHalted height seed seen).stk (Fin.castAdd 16 j)=[] := by
          change Fin.addCases (m := 66) (n := 16) (motive := fun _ => LateThinPrefixWord)
            (fun _ : Fin 66 => []) _ (Fin.castAdd 16 j)=[]
          rw [Fin.addCases_left]
        simp only [lateThinPrefixBase,Fin.addCases_left,low]
      · intro j apart
        fin_cases j <;> first | rfl | exact False.elim (apart rfl)
    · intro j _
      simp only [lateThinPrefixBase,Fin.addCases_right]

/-- The prefix selection clock charges the initial copy, native selector and final row reversal. -/
noncomputable def steinerUnaryLateThinPrefixClock (height : ℕ) : Polynomial ℕ :=
  let selection := steinerUnaryLateThinReplayClock height
  selection+Polynomial.C (3*steinerFinTM2PushBound (LateThinPrefixSelect height))*selection+Polynomial.C 2*Polynomial.X+Polynomial.C 5

/-- Start from one original graph and finite tape, and return the exact chronological thin prefix. -/
noncomputable def steinerUnaryLateThinPrefixMachine_run (height : ℕ) {n : ℕ}
    (graph : List (Fin n × Fin n)) (tape : List Bool) (requests : List (Fin n × Fin n)) :
    let raw := encodeSteinerUnaryGraphSeedStart graph tape
    let pending := encodeSteinerUnaryCutRowStream requests
    let seed := steinerUnaryLateHubSeedPrefix graph tape
    let thin := steinerUnaryLateThinReplayRows height graph tape [] requests
    LateThinPrefixRun (steinerUnaryLateThinPrefixStart height raw pending)
      (steinerUnaryLateThinPrefixHalted height raw seed (encodeSteinerUnaryCutRowStream thin))
      ((steinerUnaryLateThinPrefixClock height).eval (seed.length+pending.length)) := by
  intro raw pending seed thin
  let old := encodeSteinerUnaryCutRowStream thin.reverse
  let next := encodeSteinerUnaryCutRowStream thin
  let selectStart := steinerUnaryLateThinReplayStart height pending seed []
  let selectFinal := steinerUnaryLateThinReplayHalted height seed old
  let acts := lateThinPrefixBase raw selectFinal.stk
  have seedShape : seed=steinerGraphSeedEarlyDivider::raw.reverse := by
    simp only [seed,steinerUnaryLateHubSeedPrefix,List.reverse_append,List.reverse_singleton,List.singleton_append]
    rfl
  have init := lateThinPrefixInitialize height raw pending
  rw [← seedShape] at init
  have child := steinerUnaryLateThinReplayMachine_run height graph tape [] requests
  change EvalsToInTime (LateThinPrefixSelect height).step selectStart (some selectFinal)
    ((steinerUnaryLateThinReplayClock height).eval (seed.length+pending.length+0)) at child
  have select := StackIndexEmbedding.mountedReturn_run lateThinPrefixSelectSlots lateThinPrefixSelectTag lateThinPrefixReverseEntry
    (lateThinPrefixBase raw (fun _ => [])) (base := (LateThinPrefixSelect height).m) (host := lateThinPrefixProgram height)
    (fun _ => rfl) child
  change LateThinPrefixRun (lateThinPrefixSelectMounted height raw selectStart) (lateThinPrefixSelectMounted height raw selectFinal) _ at select
  let reverseStart := initList LateThinPrefixReverse old
  let reverseFinal := haltList LateThinPrefixReverse next
  have childReverse := steinerUnaryReverseCutRowsMachine_run thin.reverse
  rw [List.reverse_reverse] at childReverse
  change EvalsToInTime LateThinPrefixReverse.step reverseStart (some reverseFinal) (3*old.length+1) at childReverse
  have reverse := StackIndexEmbedding.mountedReturn_run lateThinPrefixReverseSlots lateThinPrefixReverseTag .finish acts
    (base := LateThinPrefixReverse.m) (host := lateThinPrefixProgram height) (fun _ => rfl) childReverse
  change LateThinPrefixRun (lateThinPrefixReverseMounted height acts reverseStart) (lateThinPrefixReverseMounted height acts reverseFinal) _ at reverse
  have shape : (lateThinPrefixReverseMounted height acts reverseStart).stk=acts := by
    rw [lateThinPrefixReverseMounted_tapes]
    funext i
    by_cases used : ∃ j, lateThinPrefixReverseSlots j=i
    · obtain ⟨j,rfl⟩ := used
      rw [StackIndexEmbedding.tapesAt_image]
      fin_cases j <;> rfl
    · exact StackIndexEmbedding.tapesAt_extra _ _ _ (fun j eq => used ⟨j,eq⟩)
  have handoff : lateThinPrefixSelectMounted height raw selectFinal=lateThinPrefixReverseMounted height acts reverseStart :=
    congrArg (TM2.Cfg.mk (some lateThinPrefixReverseEntry) lateThinPrefixInitial)
      ((lateThinPrefixSelectMounted_tapes height raw selectFinal).trans shape.symm)
  rw [← handoff] at reverse
  have endRun : LateThinPrefixRun (lateThinPrefixReverseMounted height acts reverseFinal)
      (steinerUnaryLateThinPrefixHalted height raw seed next) 1 := by
    refine ⟨⟨1,?_⟩,le_rfl⟩
    have state : (lateThinPrefixReverseMounted height acts reverseFinal).l=some LateThinPrefixLabel.finish := rfl
    change ((lateThinPrefixReverseMounted height acts reverseFinal).l.map fun l =>
      TM2.stepAux (lateThinPrefixProgram height l) (lateThinPrefixReverseMounted height acts reverseFinal).var
        (lateThinPrefixReverseMounted height acts reverseFinal).stk)=_
    rw [state,lateThinPrefixReverseMounted_tapes,lateThinPrefixReverseEnd]
    rfl
  have whole := lateThinPrefixThen (lateThinPrefixThen (lateThinPrefixThen init select) reverse) endRun
  let budget := (steinerUnaryLateThinReplayClock height).eval (seed.length+pending.length)
  let growth := steinerFinTM2PushBound (LateThinPrefixSelect height)
  have lengthBound := steinerFinTM2FrameLength_le (LateThinPrefixSelect height) child 73
  change old.length≤0+growth*(steinerUnaryLateThinReplayClock height).eval (seed.length+pending.length+0) at lengthBound
  simp only [Nat.zero_add,Nat.add_zero] at lengthBound
  have base : raw.length≤seed.length+pending.length := by rw [seedShape]; simp only [List.length_cons,List.length_reverse]; omega
  refine ⟨whole.toEvalsTo,whole.steps_le_m.trans ?_⟩
  simp only [steinerUnaryLateThinPrefixClock,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X,Nat.add_zero]
  change 2*raw.length+3+budget+(3*old.length+1)+1≤budget+(3*growth)*budget+2*(seed.length+pending.length)+5
  rw [Nat.mul_assoc]
  change old.length≤growth*budget at lengthBound
  omega

theorem steinerUnaryLateThinPrefixHalted_words (height : ℕ) (raw seed rows : LateThinPrefixWord) :
    let output := steinerUnaryLateThinPrefixHalted height raw seed rows
    output.stk 82=raw ∧ output.stk 80=seed ∧ output.stk 85=rows := ⟨rfl,rfl,rfl⟩

end OnlineReachabilityPreservers
