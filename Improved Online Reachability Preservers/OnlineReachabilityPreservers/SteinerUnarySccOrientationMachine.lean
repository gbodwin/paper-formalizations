import OnlineReachabilityPreservers.SteinerStackWordCopy
import OnlineReachabilityPreservers.SteinerUnaryCanonicalGraphWordMachine
import OnlineReachabilityPreservers.SteinerUnaryReverseGraphMachine

/-! Prepare the canonical graph in both directions for the SCC connector trees. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev SccOrientationSymbol := SteinerUnaryCappedRowsSymbol
private abbrev SccOrientationWord := List SccOrientationSymbol
private abbrev SccOrientationCanon := steinerUnaryCanonicalGraphWordMachine
private abbrev SccOrientationReverse := steinerUnaryReverseGraphMachine

private instance : Fintype SccOrientationSymbol := SccOrientationCanon.Γk₀Fin
private instance : Fintype SccOrientationCanon.Λ := SccOrientationCanon.ΛFin
private instance : Fintype SccOrientationCanon.σ := SccOrientationCanon.σFin
private instance : Fintype SccOrientationReverse.Λ := SccOrientationReverse.ΛFin
private instance : Fintype SccOrientationReverse.σ := SccOrientationReverse.σFin

private inductive SccOrientationLabel where
  | duplicate | restore | feedReverse
  | normalize (transpose : Bool) (state : SccOrientationCanon.Λ)
  | reverse (state : SccOrientationReverse.Λ)
  | finish
  deriving Fintype

private abbrev SccOrientationRegister := Option SccOrientationSymbol × SccOrientationCanon.σ × SccOrientationReverse.σ
private abbrev SccOrientationCode := StackMachineTag.Program (Fin 14) SccOrientationSymbol SccOrientationLabel SccOrientationRegister
private def sccOrientationInitial : SccOrientationRegister := (none,SccOrientationCanon.initialState,SccOrientationReverse.initialState)
private def sccOrientationRecord (seen : Option SccOrientationSymbol) : SccOrientationRegister :=
  (seen,SccOrientationCanon.initialState,SccOrientationReverse.initialState)

private def sccOrientationCopy : StackWordCopy (Fin 14) SccOrientationSymbol SccOrientationLabel SccOrientationRegister where
  source := 5
  scratch := 12
  destination := 13
  source_scratch := by decide
  source_destination := by decide
  scratch_destination := by decide
  scan := .duplicate
  restore := .restore
  after := some (.normalize false SccOrientationCanon.main)
  initial := sccOrientationInitial
  record := sccOrientationRecord
  read := Prod.fst
  read_record _ := rfl

private def sccOrientationFeed : StackPrefixMove (Fin 14) SccOrientationSymbol SccOrientationLabel SccOrientationRegister where
  source := 13
  destination := 5
  apart := by decide
  delimiter := none
  insert := []
  again := .feedReverse
  after := some (.reverse SccOrientationReverse.main)
  initial := sccOrientationInitial
  record := sccOrientationRecord
  read := Prod.fst
  read_record _ := rfl

private def sccOrientationCanonPorts (transpose : Bool) : Fin 12 → Fin 14 := ![if transpose then 13 else 0,1,2,3,4,5,6,7,8,9,10,11]
private def sccOrientationCanonSlots (transpose : Bool) : Fin 12 ↪ Fin 14 where
  toFun := sccOrientationCanonPorts transpose
  inj' := by
    change ∀ a b : Fin 12, sccOrientationCanonPorts transpose a=sccOrientationCanonPorts transpose b → a=b
    cases transpose <;> decide

private def sccOrientationReversePorts : Fin 3 → Fin 14 := ![5,12,13]
private def sccOrientationReverseSlots : Fin 3 ↪ Fin 14 where
  toFun := sccOrientationReversePorts
  inj' := by
    change ∀ a b : Fin 3, sccOrientationReversePorts a=sccOrientationReversePorts b → a=b
    decide

private def sccOrientationCanonTag (transpose : Bool) : StackMachineTag SccOrientationSymbol SccOrientationSymbol
    SccOrientationCanon.Λ SccOrientationLabel SccOrientationCanon.σ SccOrientationRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister reg := (none,reg,SccOrientationReverse.initialState)
  readRegister := fun reg => reg.2.1
  writeLabel := .normalize transpose
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def sccOrientationReverseTag : StackMachineTag SccOrientationSymbol SccOrientationSymbol
    SccOrientationReverse.Λ SccOrientationLabel SccOrientationReverse.σ SccOrientationRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister reg := (none,SccOrientationCanon.initialState,reg)
  readRegister := fun reg => reg.2.2
  writeLabel := .reverse
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def sccOrientationCanonReturn (transpose : Bool) : SccOrientationLabel :=
  if transpose then .finish else .feedReverse

private def sccOrientationProgram : SccOrientationLabel → SccOrientationCode
  | .duplicate => sccOrientationCopy.scanCode
  | .restore => sccOrientationCopy.restorePart.code
  | .feedReverse => sccOrientationFeed.code
  | .normalize transpose state => StackIndexEmbedding.statement (sccOrientationCanonSlots transpose) <|
      (sccOrientationCanonTag transpose).returningStatement (sccOrientationCanonReturn transpose) (SccOrientationCanon.m state)
  | .reverse state => StackIndexEmbedding.statement sccOrientationReverseSlots <|
      sccOrientationReverseTag.returningStatement (.normalize true SccOrientationCanon.main) (SccOrientationReverse.m state)
  | .finish => halt

/-- Produce the two canonical orientations from one original graph word. -/
abbrev steinerUnarySccOrientationMachine : FinTM2 where
  K := Fin 14
  k₀ := 5
  k₁ := 0
  Γ _ := SccOrientationSymbol
  Λ := SccOrientationLabel
  σ := SccOrientationRegister
  main := .duplicate
  initialState := sccOrientationInitial
  m := sccOrientationProgram

private abbrev SccOrientationHost := steinerUnarySccOrientationMachine
private abbrev SccOrientationTapes := Fin 14 → SccOrientationWord
private structure SccOrientationFields where
  forward : SccOrientationWord := []
  live : SccOrientationWord := []
  backward : SccOrientationWord := []
private def sccOrientationTapes (f : SccOrientationFields) : SccOrientationTapes :=
  fun port => if port=0 then f.forward else if port=5 then f.live else if port=13 then f.backward else []
private def sccOrientationCfg (label : Option SccOrientationLabel) (f : SccOrientationFields) : SccOrientationHost.Cfg :=
  ⟨label,sccOrientationInitial,sccOrientationTapes f⟩
private abbrev SccOrientationRun (first last : SccOrientationHost.Cfg) (ticks : ℕ) :=
  EvalsToInTime SccOrientationHost.step first (some last) ticks

/-- Both original vertex headers and canonical adjacencies are returned in forward order. -/
def steinerUnarySccOrientationHalted (forward backward : SccOrientationWord) : steinerUnarySccOrientationMachine.Cfg :=
  sccOrientationCfg none {forward,backward}

private def sccOrientationThen {first middle last : SccOrientationHost.Cfg} {x y : ℕ}
    (before : SccOrientationRun first middle x) (after : SccOrientationRun middle last y) :
    SccOrientationRun first last (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ before after

private def sccOrientationCopyRun (raw : SccOrientationWord) :
    SccOrientationRun (initList SccOrientationHost raw)
      (sccOrientationCfg (some (.normalize false SccOrientationCanon.main)) {live := raw,backward := raw.reverse})
      (2*raw.length+2) := by
  let tapes := sccOrientationTapes {live := raw}
  have run := sccOrientationCopy.run (host := sccOrientationProgram) rfl rfl raw tapes rfl rfl
  have entered : sccOrientationCfg (some .duplicate) {live := raw} = initList SccOrientationHost raw := by
    apply congrArg (fun t : SccOrientationTapes => (⟨some .duplicate,sccOrientationInitial,t⟩ : SccOrientationHost.Cfg))
    funext port
    fin_cases port <;> rfl
  have returned : Function.update tapes 13 (raw.reverse++tapes 13) =
      sccOrientationTapes {live := raw,backward := raw.reverse} := by
    change Function.update tapes 13 (raw.reverse++[]) = _
    rw [List.append_nil]
    funext port
    fin_cases port <;> rfl
  change SccOrientationRun (sccOrientationCfg (some .duplicate) {live := raw})
    ⟨some (.normalize false SccOrientationCanon.main),sccOrientationInitial,Function.update tapes 13 (raw.reverse++tapes 13)⟩
      (2*raw.length+2) at run
  rw [entered,returned] at run
  exact run

private def sccOrientationFeedRun (raw forward : SccOrientationWord) :
    SccOrientationRun (sccOrientationCfg (some .feedReverse) {forward,backward := raw.reverse})
      (sccOrientationCfg (some (.reverse SccOrientationReverse.main)) {forward,live := raw}) (raw.length+1) := by
  let tapes := sccOrientationTapes {forward,backward := raw.reverse}
  have move := sccOrientationFeed.runAll (host := sccOrientationProgram) rfl raw.reverse tapes rfl rfl
  change SccOrientationRun (sccOrientationCfg (some .feedReverse) {forward,backward := raw.reverse})
    ⟨some (.reverse SccOrientationReverse.main),sccOrientationInitial,Function.update (Function.update tapes 5 (raw.reverse.reverse++[])) 13 []⟩
      (raw.reverse.length+1) at move
  rw [List.reverse_reverse,List.append_nil,List.length_reverse] at move
  have returned : Function.update (Function.update tapes 5 raw) 13 [] = sccOrientationTapes {forward,live := raw} := by
    funext port
    fin_cases port <;> rfl
  rw [returned] at move
  exact move

private def sccOrientationCanonPassive (transpose : Bool) (f : SccOrientationFields) : SccOrientationTapes :=
  if transpose then sccOrientationTapes {forward := f.forward} else sccOrientationTapes {backward := f.backward}

private theorem sccOrientationCanonTapes (transpose : Bool) (f : SccOrientationFields) (live : Fin 12 → SccOrientationWord)
    (active : ∀ i, live i = sccOrientationTapes f (sccOrientationCanonSlots transpose i)) :
    StackIndexEmbedding.tapesAt (sccOrientationCanonSlots transpose) (fun i => (live i).map id)
      (sccOrientationCanonPassive transpose f) = sccOrientationTapes f := by
  funext port
  by_cases used : ∃ i, sccOrientationCanonSlots transpose i=port
  · obtain ⟨i,rfl⟩ := used
    rw [StackIndexEmbedding.tapesAt_image,List.map_id,active]
  · have outside (i : Fin 12) : sccOrientationCanonSlots transpose i≠port := fun same => used ⟨i,same⟩
    rw [StackIndexEmbedding.tapesAt_extra _ _ _ outside]
    cases transpose with
    | false =>
      have noForward : port≠0 := (outside 0).symm
      have noLive : port≠5 := (outside 5).symm
      simp only [sccOrientationCanonPassive,Bool.false_eq_true,ite_false,sccOrientationTapes,noForward,noLive]
    | true =>
      have noBackward : port≠13 := (outside 0).symm
      have noLive : port≠5 := (outside 5).symm
      simp only [sccOrientationCanonPassive,ite_true,sccOrientationTapes,noBackward,noLive,ite_false]

private noncomputable def sccOrientationCanonRun (transpose : Bool) (passive : SccOrientationWord)
    {input output : SccOrientationWord}
    (before : TM2OutputsInTime SccOrientationCanon input (some output) (steinerUnaryCanonicalGraphWordClock.eval input.length)) :
    let first : SccOrientationFields := if transpose then {forward := passive,live := input} else {live := input,backward := passive}
    let last : SccOrientationFields := if transpose then {forward := passive,backward := output} else {forward := output,backward := passive}
    SccOrientationRun (sccOrientationCfg (some (.normalize transpose SccOrientationCanon.main)) first)
      (sccOrientationCfg (some (sccOrientationCanonReturn transpose)) last) (steinerUnaryCanonicalGraphWordClock.eval input.length) := by
  intro first last
  let source := initList SccOrientationCanon input
  let done := haltList SccOrientationCanon output
  let next := sccOrientationCanonReturn transpose
  let extra := sccOrientationCanonPassive transpose first
  let mount := StackIndexEmbedding.mountedReturn (sccOrientationCanonSlots transpose) (sccOrientationCanonTag transpose) next extra
  have native := StackIndexEmbedding.mountedReturn_run (sccOrientationCanonSlots transpose) (sccOrientationCanonTag transpose)
    next extra (base := SccOrientationCanon.m) (host := sccOrientationProgram) (fun _ => rfl) before
  have entered : mount source=sccOrientationCfg (some (.normalize transpose SccOrientationCanon.main)) first := by
    apply congrArg (fun t : SccOrientationTapes => (⟨some (.normalize transpose SccOrientationCanon.main),sccOrientationInitial,t⟩ :
      SccOrientationHost.Cfg))
    apply sccOrientationCanonTapes transpose first source.stk
    intro i
    cases transpose <;> fin_cases i <;> rfl
  have returned : mount done=sccOrientationCfg (some next) last := by
    have sameExtra : extra=sccOrientationCanonPassive transpose last := by cases transpose <;> rfl
    apply congrArg (fun t : SccOrientationTapes => (⟨some next,sccOrientationInitial,t⟩ : SccOrientationHost.Cfg))
    change StackIndexEmbedding.tapesAt (sccOrientationCanonSlots transpose) (fun i => (done.stk i).map id) extra = _
    rw [sameExtra]
    apply sccOrientationCanonTapes transpose last done.stk
    intro i
    cases transpose <;> fin_cases i <;> rfl
  change SccOrientationRun (mount source) (mount done) _ at native
  rw [entered,returned] at native
  exact native

private theorem sccOrientationReverseTapes (forward data : SccOrientationWord) (live : Fin 3 → SccOrientationWord)
    (active : ∀ i, live i = sccOrientationTapes {forward,live := data} (sccOrientationReverseSlots i)) :
    StackIndexEmbedding.tapesAt sccOrientationReverseSlots (fun i => (live i).map id) (sccOrientationTapes {forward}) =
      sccOrientationTapes {forward,live := data} := by
  funext port
  by_cases used : ∃ i, sccOrientationReverseSlots i=port
  · obtain ⟨i,rfl⟩ := used
    rw [StackIndexEmbedding.tapesAt_image,List.map_id,active]
  · have outside (i : Fin 3) : sccOrientationReverseSlots i≠port := fun same => used ⟨i,same⟩
    have noLive : port≠5 := (outside 0).symm
    rw [StackIndexEmbedding.tapesAt_extra _ _ _ outside]
    simp only [sccOrientationTapes,noLive,ite_false]

private noncomputable def sccOrientationReverseRun {n : ℕ} (graph : List (Fin n × Fin n)) (forward : SccOrientationWord) :
    let input := encodeSteinerUnaryGraphHopCodes graph
    let output := encodeSteinerUnaryGraphHopCodes (graph.map Prod.swap)
    SccOrientationRun (sccOrientationCfg (some (.reverse SccOrientationReverse.main)) {forward,live := input})
      (sccOrientationCfg (some (.normalize true SccOrientationCanon.main)) {forward,live := output}) (3*input.length+2) := by
  intro input output
  let first := initList SccOrientationReverse input
  let last := haltList SccOrientationReverse output
  let next := SccOrientationLabel.normalize true SccOrientationCanon.main
  let extra := sccOrientationTapes {forward}
  let mount := StackIndexEmbedding.mountedReturn sccOrientationReverseSlots sccOrientationReverseTag next extra
  have reversed := steinerUnaryReverseGraphMachine_run (n,graph.map steinerUnaryArcValues)
  rw [steinerUnaryReverseGraphAnswer_fin graph] at reversed
  have native := StackIndexEmbedding.mountedReturn_run sccOrientationReverseSlots sccOrientationReverseTag next extra
    (base := SccOrientationReverse.m) (host := sccOrientationProgram) (fun _ => rfl) reversed
  have entered : mount first=sccOrientationCfg (some (.reverse SccOrientationReverse.main)) {forward,live := input} := by
    apply congrArg (fun t : SccOrientationTapes => (⟨some (.reverse SccOrientationReverse.main),sccOrientationInitial,t⟩ :
      SccOrientationHost.Cfg))
    apply sccOrientationReverseTapes forward input first.stk
    intro i
    fin_cases i <;> rfl
  have returned : mount last=sccOrientationCfg (some next) {forward,live := output} := by
    apply congrArg (fun t : SccOrientationTapes => (⟨some next,sccOrientationInitial,t⟩ : SccOrientationHost.Cfg))
    apply sccOrientationReverseTapes forward output last.stk
    intro i
    fin_cases i <;> rfl
  change SccOrientationRun (mount first) (mount last) (3*input.length+2) at native
  rw [entered,returned] at native
  exact native

/-- Two native normalizations plus linear copying and reversal. -/
noncomputable def steinerUnarySccOrientationClock : Polynomial ℕ :=
  Polynomial.C 2*steinerUnaryCanonicalGraphWordClock+Polynomial.C 6*Polynomial.X+Polynomial.C 6

/-- Canonicalize both orientations of one original graph, including isolated vertices. -/
noncomputable def steinerUnarySccOrientationMachine_run {n : ℕ} (graph : List (Fin n × Fin n)) :
    let input := encodeSteinerUnaryGraphHopCodes graph
    let forward := encodeSteinerUnaryGraphHopCodes (steinerPresentArcQueries graph.toFinset)
    let backward := encodeSteinerUnaryGraphHopCodes (steinerPresentArcQueries (reverseArcs graph.toFinset))
    SccOrientationRun (initList SccOrientationHost input) (steinerUnarySccOrientationHalted forward backward)
      (steinerUnarySccOrientationClock.eval input.length) := by
  intro input forward backward
  have copy := sccOrientationCopyRun input
  have augmented := sccOrientationCanonRun false input.reverse (steinerUnaryCanonicalGraphWordMachine_run graph)
  have restore := sccOrientationFeedRun input forward
  have swapped := sccOrientationReverseRun graph forward
  have normalize := steinerUnaryCanonicalGraphWordMachine_run (graph.map Prod.swap)
  rw [toFinset_map_swap_reverseArcs] at normalize
  have done := sccOrientationCanonRun true forward normalize
  have final : SccOrientationRun (sccOrientationCfg (some .finish) {forward,backward})
      (steinerUnarySccOrientationHalted forward backward) 1 := ⟨⟨1,rfl⟩,le_rfl⟩
  have both := sccOrientationThen (sccOrientationThen (sccOrientationThen (sccOrientationThen (sccOrientationThen
    copy augmented) restore) swapped) done) final
  have sameSize : (encodeSteinerUnaryGraphHopCodes (graph.map Prod.swap)).length = input.length := by
    rw [← steinerUnaryReverseGraphAnswer_fin graph]
    exact steinerUnaryReverseGraphAnswer_length (n,graph.map steinerUnaryArcValues)
  rw [sameSize] at both
  refine ⟨both.toEvalsTo,both.steps_le_m.trans ?_⟩
  change 2*input.length+2+steinerUnaryCanonicalGraphWordClock.eval input.length+(input.length+1)+(3*input.length+2)+
    steinerUnaryCanonicalGraphWordClock.eval input.length+1 ≤ _
  simp only [steinerUnarySccOrientationClock,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X]
  omega

end OnlineReachabilityPreservers
