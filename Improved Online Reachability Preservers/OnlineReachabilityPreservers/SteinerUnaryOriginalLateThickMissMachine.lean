import OnlineReachabilityPreservers.SteinerUnaryOriginalLateThinCandidateMachine

/-! Observe an unhit thick request at the actual late decision and non-diagonal candidate tapes. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev LateMissSymbol := SteinerGraphSeedStartSymbol
private abbrev LateMissWord := List LateMissSymbol
private abbrev LateMissPorts := Fin (66+1)
private abbrev LateMissChild (height : ℕ) := steinerUnaryOriginalLateThinCandidateMachine height
private instance : Fintype LateMissSymbol := (LateMissChild 0).Γk₀Fin
private instance : DecidableEq LateMissSymbol :=
  inferInstanceAs (DecidableEq (Unit ⊕ (Bool ⊕ (Bool ⊕ Option Bool))))
private instance : Fintype (LateMissChild 0).Λ := (LateMissChild 0).ΛFin
private instance : Fintype (LateMissChild 0).σ := (LateMissChild 0).σFin

private inductive LateMissLabel where
  | child (stage : (LateMissChild 0).Λ) | watch
  deriving Fintype

private abbrev LateMissRegister := Option LateMissSymbol × (LateMissChild 0).σ
private abbrev LateMissCode := StackMachineTag.Program LateMissPorts LateMissSymbol LateMissLabel LateMissRegister
private def lateMissRead (seen : Option LateMissSymbol) : LateMissRegister := (seen,(LateMissChild 0).initialState)
private def lateMissInitial : LateMissRegister := lateMissRead none
private def lateMissSlots : Fin 66 ↪ LateMissPorts := Fin.castAddEmb 1
private def lateMissTag : LateMissSymbol := steinerGraphSeedWordSymbol (some false)
private def lateMissMarker : LateMissSymbol := steinerGraphSeedWordSymbol (some true)

private def lateMissChildTag : StackMachineTag LateMissSymbol LateMissSymbol (LateMissChild 0).Λ
    LateMissLabel (LateMissChild 0).σ LateMissRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister r := (none,r)
  readRegister := Prod.snd
  writeLabel := .child
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def lateMissStop : LateMissCode := load (fun _ => lateMissInitial) halt
private def lateMissProgram (height : ℕ) : LateMissLabel → LateMissCode
  | .child stage => StackIndexEmbedding.statement lateMissSlots
      (lateMissChildTag.returningStatement .watch ((LateMissChild height).m stage))
  | .watch => peek 48 (fun _ seen => lateMissRead seen) <|
      branch (fun r => decide (r.1=some lateMissTag))
        (peek 64 (fun _ seen => lateMissRead seen) <|
          branch (fun r => r.1.isSome) (push 66 (fun _ => lateMissMarker) lateMissStop) lateMissStop)
        lateMissStop

/-- Keep the current directed candidate and emit a marker only for an unhit thick non-diagonal request. -/
abbrev steinerUnaryOriginalLateThickMissMachine (height : ℕ) : FinTM2 where
  K := LateMissPorts
  k₀ := 56
  k₁ := 66
  Γ _ := LateMissSymbol
  Λ := LateMissLabel
  σ := LateMissRegister
  main := .child (LateMissChild height).main
  initialState := lateMissInitial
  m := lateMissProgram height

private abbrev LateMissHost := steinerUnaryOriginalLateThickMissMachine
private abbrev LateMissTapes := LateMissPorts → LateMissWord
private abbrev LateMissRun {height : ℕ} (first last : (LateMissHost height).Cfg) (ticks : ℕ) :=
  EvalsToInTime (LateMissHost height).step first (some last) ticks

private def lateMissTapes (low : Fin 66 → LateMissWord) (markers : LateMissWord) : LateMissTapes :=
  Fin.addCases low (fun _ => markers)
private def lateMissCfg (height : ℕ) (stage : Option LateMissLabel) (low : Fin 66 → LateMissWord) (markers : LateMissWord) :
    (LateMissHost height).Cfg := ⟨stage,lateMissInitial,lateMissTapes low markers⟩

/-- Start with one original request frame and the previous miss indicators. -/
def steinerUnaryOriginalLateThickMissStart (height : ℕ) (input markers : LateMissWord) : (LateMissHost height).Cfg :=
  lateMissCfg height (some (LateMissHost height).main) (steinerUnaryOriginalLateThinCandidateStart height input).stk markers

/-- The returned low bank is exactly the candidate worker's response. -/
def steinerUnaryOriginalLateThickMissHalted (height : ℕ) (candidate : (LateMissChild height).Cfg) (markers : LateMissWord) :
    (LateMissHost height).Cfg := lateMissCfg height none candidate.stk markers

/-- Test the actual late route and the existence of a non-diagonal candidate. -/
def steinerUnaryOriginalLateThickMissFlag {n : ℕ} (demand : Fin n × Fin n) : Option (SteinerLateIntervalRoute n) → Bool
  | some .missedThick => decide (demand.1≠demand.2)
  | _ => false

/-- The mark's only payload is the exact occurrence of a missed thick demand. -/
def steinerUnaryOriginalLateThickMissPrepend (seen : Bool) (markers : LateMissWord) : LateMissWord :=
  if seen then lateMissMarker::markers else markers

private def lateMissThen {height : ℕ} {first middle last : (LateMissHost height).Cfg} {x y : ℕ}
    (before : LateMissRun first middle x) (after : LateMissRun middle last y) :
    LateMissRun first last (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ before after

private noncomputable def lateMissMounted (height : ℕ) (markers : LateMissWord) (state : (LateMissChild height).Cfg) :
    (LateMissHost height).Cfg :=
  StackIndexEmbedding.mountedReturn lateMissSlots lateMissChildTag .watch (lateMissTapes (fun _ => []) markers) state

private theorem lateMissMounted_tapes (height : ℕ) (markers : LateMissWord) (state : (LateMissChild height).Cfg) :
    (lateMissMounted height markers state).stk=lateMissTapes state.stk markers := by
  change StackIndexEmbedding.tapesAt lateMissSlots (fun i => (state.stk i).map id) (lateMissTapes (fun _ => []) markers)=_
  simp only [List.map_id]
  funext p
  refine Fin.addCases (m := 66) (n := 1) ?_ ?_ p
  · intro i
    change StackIndexEmbedding.tapesAt lateMissSlots state.stk (lateMissTapes (fun _ => []) markers)
      (lateMissSlots i)=_
    rw [StackIndexEmbedding.tapesAt_image]
    simp only [lateMissTapes,Fin.addCases_left]
  · intro i
    rw [StackIndexEmbedding.tapesAt_extra]
    · simp only [lateMissTapes,Fin.addCases_right]
    · intro j same
      have val := congrArg Fin.val same
      change j.val=66+i.val at val
      omega

private theorem lateMissPush (low : Fin 66 → LateMissWord) (markers : LateMissWord) :
    Function.update (lateMissTapes low markers) 66 (lateMissMarker::markers)=lateMissTapes low (lateMissMarker::markers) := by
  funext p
  refine Fin.addCases (m := 66) (n := 1) ?_ ?_ p
  · intro i
    have away : Fin.castAdd 1 i≠(66 : LateMissPorts) := by
      intro same
      have val := congrArg Fin.val same
      change i.val=66 at val
      omega
    simp only [Function.update_of_ne away,lateMissTapes,Fin.addCases_left]
  · intro i
    have zero : i=0 := Subsingleton.elim _ _
    subst i
    rfl

private def lateMissWatch (height : ℕ) (candidate : (LateMissChild height).Cfg) (markers : LateMissWord) :
    let marked := decide ((candidate.stk 48).head?=some lateMissTag)&&(candidate.stk 64).head?.isSome
    LateMissRun (lateMissCfg height (some .watch) candidate.stk markers)
      (steinerUnaryOriginalLateThickMissHalted height candidate (steinerUnaryOriginalLateThickMissPrepend marked markers)) 1 := by
  intro marked
  let tapes := lateMissTapes candidate.stk markers
  refine ⟨⟨1,?_⟩,le_rfl⟩
  change some (TM2.stepAux (lateMissProgram height .watch) lateMissInitial tapes)=_
  have route : tapes 48=candidate.stk 48 := rfl
  have row : tapes 64=candidate.stk 64 := rfl
  have previous : tapes 66=markers := rfl
  by_cases miss : (candidate.stk 48).head?=some lateMissTag <;>
    cases found : (candidate.stk 64).head?.isSome <;>
    simp only [lateMissProgram,TM2.stepAux,route,row,previous,lateMissRead,miss,decide_true,decide_false,found,
      Bool.cond_true,Bool.cond_false,lateMissStop,lateMissPush,tapes,marked,Bool.true_and,Bool.false_and,
      steinerUnaryOriginalLateThickMissPrepend,Bool.false_eq_true,ite_true,ite_false,
      steinerUnaryOriginalLateThickMissHalted,lateMissCfg] <;> rfl

private theorem lateMissCandidateMode {n : ℕ} (height : ℕ) (graph : List (Fin n × Fin n))
    (demand : Fin n × Fin n) (tape : List Bool) (suffix : LateMissWord) :
    let answer := steinerUnaryOriginalLateThinCandidateFinal height graph demand tape suffix
    let route := steinerUnaryOriginalLateDecisionAnswer height graph demand tape
    answer.stk 48=(route.map (fun mode => steinerUnaryLateIntervalRouteReply mode [])).getD [] := by
  rfl

private theorem lateMissFlagExact {n : ℕ} (height : ℕ) (graph : List (Fin n × Fin n))
    (demand : Fin n × Fin n) (tape : List Bool) (suffix : LateMissWord) :
    let answer := steinerUnaryOriginalLateThinCandidateFinal height graph demand tape suffix
    let route := steinerUnaryOriginalLateDecisionAnswer height graph demand tape
    (decide ((answer.stk 48).head?=some lateMissTag)&&(answer.stk 64).head?.isSome)=
      steinerUnaryOriginalLateThickMissFlag demand route := by
  intro answer route
  have savedRoute := lateMissCandidateMode height graph demand tape suffix
  have savedRow := steinerUnaryOriginalLateThinCandidateFinal_row height graph demand tape suffix
  change answer.stk 48=(route.map (fun mode => steinerUnaryLateIntervalRouteReply mode [])).getD [] at savedRoute
  change answer.stk 64=encodeSteinerUnaryCutRowStream (steinerUnaryLateThinCandidateRows demand route) at savedRow
  rw [savedRoute,savedRow]
  cases route with
  | none => rfl
  | some mode =>
    cases mode with
    | hub vertex => rfl
    | thin => rfl
    | missedThick =>
      by_cases same : demand.1=demand.2
      · simp [steinerUnaryOriginalLateThickMissFlag,steinerUnaryLateThinCandidateRows,same]
        intro _
        rfl
      · have single : steinerUnaryLateThinCandidateRows demand (some .missedThick)=[demand] := by
          unfold steinerUnaryLateThinCandidateRows
          rw [show decide (demand.1≠demand.2)=true from decide_eq_true same]
          rfl
        have hasByte : 1≤(encodeSteinerUnaryCutRowStream [demand]).length := by
          simpa only [encodeSteinerUnaryCutRowStream,List.length_map,List.length_singleton] using
            steinerUnaryArcRows_count_le_frame ([demand].map steinerUnaryArcValues)
        have nonempty : (encodeSteinerUnaryCutRowStream [demand]).head?.isSome=true := by
          cases words : encodeSteinerUnaryCutRowStream [demand] with
          | nil => rw [words,List.length_nil] at hasByte; omega
          | cons head tail => rfl
        rw [single,nonempty]
        simp only [steinerUnaryOriginalLateThickMissFlag,decide_eq_true same]
        rfl

set_option maxRecDepth 1600 in
/-- Route the original request and preserve the exact miss marker for the chronological late controller. -/
noncomputable def steinerUnaryOriginalLateThickMissMachine_one {n : ℕ} (height : ℕ) (graph : List (Fin n × Fin n))
    (demand : Fin n × Fin n) (tape : List Bool) (suffix markers : LateMissWord) :
    let input := encodeSteinerUnaryOriginalLateDecision graph demand tape suffix
    let width := (encodeSteinerUnaryOriginalLateDecision graph demand tape []).length
    let child := steinerUnaryOriginalLateThinCandidateFinal height graph demand tape suffix
    let present := steinerUnaryOriginalLateThickMissFlag demand (steinerUnaryOriginalLateDecisionAnswer height graph demand tape)
    LateMissRun (steinerUnaryOriginalLateThickMissStart height input markers)
      (steinerUnaryOriginalLateThickMissHalted height child (steinerUnaryOriginalLateThickMissPrepend present markers))
      ((steinerUnaryOriginalLateThinCandidateClock height).eval width+1) := by
  intro input width child present
  let first := steinerUnaryOriginalLateThinCandidateStart height input
  have source := steinerUnaryOriginalLateThinCandidateMachine_run height graph demand tape suffix
  have run := StackIndexEmbedding.mountedReturn_run lateMissSlots lateMissChildTag .watch (lateMissTapes (fun _ => []) markers)
    (base := (LateMissChild height).m) (host := lateMissProgram height) (fun _ => rfl) source
  change LateMissRun (lateMissMounted height markers first) (lateMissMounted height markers child) _ at run
  have incoming : lateMissMounted height markers first=steinerUnaryOriginalLateThickMissStart height input markers :=
    congrArg (fun tapes => (⟨some (LateMissHost height).main,lateMissInitial,tapes⟩ : (LateMissHost height).Cfg))
      (lateMissMounted_tapes height markers first)
  have inspected : lateMissMounted height markers child=lateMissCfg height (some .watch) child.stk markers :=
    congrArg (fun tapes => (⟨some .watch,lateMissInitial,tapes⟩ : (LateMissHost height).Cfg))
      (lateMissMounted_tapes height markers child)
  rw [incoming,inspected] at run
  have watch := lateMissWatch height child markers
  have bits := lateMissFlagExact height graph demand tape suffix
  dsimp only at watch bits
  change (decide ((child.stk 48).head?=some lateMissTag)&&(child.stk 64).head?.isSome)=present at bits
  rw [bits] at watch
  exact lateMissThen run watch

end OnlineReachabilityPreservers
