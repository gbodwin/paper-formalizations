import OnlineReachabilityPreservers.SteinerStackPrefixMove
import OnlineReachabilityPreservers.SteinerUnaryThinAdmissionMachine

/-! Read one native request row from its chronological queue. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev ThinNextSymbol := SteinerThinAdmissionSymbol
private abbrev ThinNextWord := List ThinNextSymbol

private instance : Inhabited ThinNextSymbol := ⟨Sum.inl (Sum.inl ())⟩
private instance : Fintype ThinNextSymbol := steinerUnaryThinAdmissionMachine.Γk₀Fin
private instance : DecidableEq SteinerForestScheduledJobChoiceSymbol :=
  inferInstanceAs (DecidableEq (Option SteinerForestScheduledTierOutcome ⊕ SteinerForestScheduledTierFrameSymbol))
private instance : DecidableEq SteinerGraphSeedStartSymbol :=
  inferInstanceAs (DecidableEq (Unit ⊕ (Bool ⊕ (Bool ⊕ Option Bool))))
private instance : DecidableEq SteinerForestScheduledLegEndpointSymbol :=
  inferInstanceAs (DecidableEq (Unit ⊕ (SteinerGraphSeedStartSymbol ⊕ SteinerForestScheduledJobChoiceSymbol)))
private instance : DecidableEq ThinNextSymbol :=
  inferInstanceAs (DecidableEq (SteinerGraphSeedStartSymbol ⊕ SteinerForestScheduledLegEndpointSymbol))

private def thinNextTally : ThinNextSymbol :=
  ((steinerForestOriginalRoundArrivalWord (n := 2) (1,0)).map Sum.inr).headD default

private def thinNextEnd : ThinNextSymbol :=
  ((steinerForestOriginalRoundArrivalWord (n := 1) (0,0)).map Sum.inr).headD default

private def thinNextField (rank : ℕ) : ThinNextWord := List.replicate rank thinNextTally ++ [thinNextEnd]

private theorem thinNextRow {n : ℕ} (pair : Fin n × Fin n) :
    (steinerForestOriginalRoundArrivalWord pair).map Sum.inr = thinNextField pair.1.val ++ thinNextField pair.2.val := by
  simp only [steinerForestOriginalRoundArrivalWord,thinNextField,thinNextTally,thinNextEnd]
  change ((List.replicate pair.1.val _ ++ [_]) ++ (List.replicate pair.2.val _ ++ [_])).map Sum.inr = _
  simp only [List.map_append,List.map_replicate,List.map_singleton]
  rfl

private inductive ThinNextLabel where
  | inspect | first | second | restore
  deriving DecidableEq

private instance : Fintype ThinNextLabel where
  elems := {.inspect,.first,.second,.restore}
  complete label := by cases label <;> decide

private abbrev ThinNextProgram :=
  StackMachineTag.Program (Fin 3) ThinNextSymbol ThinNextLabel (Option ThinNextSymbol)
private abbrev ThinNextMove := StackPrefixMove (Fin 3) ThinNextSymbol ThinNextLabel (Option ThinNextSymbol)

private def thinNextReadField (phase next : ThinNextLabel) : ThinNextMove where
  source := 0
  destination := 1
  apart := by decide
  delimiter := some thinNextEnd
  insert := [thinNextEnd]
  again := phase
  after := some next
  initial := none
  record := id
  read := id
  read_record _ := rfl

private def thinNextRestore : ThinNextMove where
  source := 1
  destination := 2
  apart := by decide
  delimiter := none
  insert := []
  again := .restore
  after := none
  initial := none
  record := id
  read := id
  read_record _ := rfl

private def thinNextProgram : ThinNextLabel → ThinNextProgram
  | .inspect => peek 0 (fun _ head => head) <|
      branch (fun reg => reg.isSome)
        (load (fun _ => none) (goto fun _ => .first))
        (load (fun _ => none) halt)
  | .first => (thinNextReadField .first .second).code
  | .second => (thinNextReadField .second .restore).code
  | .restore => thinNextRestore.code

/-- Leave the unread queue intact after its first row and return that row in
its original symbol order on a separate tape. -/
abbrev steinerUnaryThinNextArrivalMachine : FinTM2 where
  K := Fin 3
  k₀ := 0
  k₁ := 2
  Γ _ := ThinNextSymbol
  Λ := ThinNextLabel
  σ := Option ThinNextSymbol
  main := .inspect
  initialState := none
  m := thinNextProgram

private abbrev ThinNextHost := steinerUnaryThinNextArrivalMachine
private abbrev ThinNextRun (first last : ThinNextHost.Cfg) (time : ℕ) :=
  EvalsToInTime ThinNextHost.step first (some last) time

private def thinNextTapes (queue scratch output : ThinNextWord) : Fin 3 → ThinNextWord :=
  ![queue,scratch,output]

private def thinNextCfg (phase : Option ThinNextLabel) (queue scratch output : ThinNextWord) : ThinNextHost.Cfg :=
  ⟨phase,none,thinNextTapes queue scratch output⟩

def steinerUnaryThinNextArrivalStart (queue output : ThinNextWord) : ThinNextHost.Cfg :=
  thinNextCfg (some .inspect) queue [] output

def steinerUnaryThinNextArrivalHalted (remaining output : ThinNextWord) : ThinNextHost.Cfg :=
  thinNextCfg none remaining [] output

private def thinNextThen {first middle last : ThinNextHost.Cfg} {m n : ℕ}
    (before : ThinNextRun first middle m) (after : ThinNextRun middle last n) : ThinNextRun first last (m+n) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ before after

private def thinNextFieldRun (phase next : ThinNextLabel) (rank : ℕ)
    (queue scratch output : ThinNextWord) (entry : thinNextProgram phase=(thinNextReadField phase next).code) :
    ThinNextRun (thinNextCfg (some phase) (thinNextField rank++queue) scratch output)
      (thinNextCfg (some next) queue ((thinNextField rank).reverse++scratch) output) (rank+1) := by
  let part := thinNextReadField phase next
  let tapes := thinNextTapes (thinNextField rank++queue) scratch output
  have shape : tapes part.source = List.replicate rank thinNextTally ++ (thinNextEnd::queue) := by
    simp only [tapes,thinNextTapes,part,thinNextReadField,thinNextField,List.append_assoc,List.singleton_append]
    rfl
  have moved := part.runUnary (host := thinNextProgram) entry thinNextTally rank (thinNextEnd::queue) tapes shape
    (by
      change decide (some thinNextTally ≠ some thinNextEnd) = true
      decide) rfl
  have chart : part.afterTapes (List.replicate rank thinNextTally) (thinNextEnd::queue) tapes =
      thinNextTapes queue ((thinNextField rank).reverse++scratch) output := by
    funext i
    fin_cases i <;> simp [StackPrefixMove.afterTapes,part,thinNextReadField,tapes,thinNextField,thinNextTapes]
  rw [chart] at moved
  exact moved

private def thinNextRestoreRun (queue row output : ThinNextWord) :
    ThinNextRun (thinNextCfg (some .restore) queue row.reverse output)
      (steinerUnaryThinNextArrivalHalted queue (row++output)) (row.length+1) := by
  let tapes := thinNextTapes queue row.reverse output
  have moved := thinNextRestore.runAll (host := thinNextProgram) rfl row.reverse tapes rfl rfl
  have chart : thinNextRestore.afterTapes row.reverse [] tapes = thinNextTapes queue [] (row++output) := by
    funext i
    fin_cases i <;> simp [StackPrefixMove.afterTapes,thinNextRestore,tapes,thinNextTapes]
  rw [chart,List.length_reverse] at moved
  exact moved

/-- Read the next original word without copying any of the subsequent queue.
The destination suffix remains untouched. -/
noncomputable def steinerUnaryThinNextArrivalMachine_run {n : ℕ} (demand : Fin n × Fin n)
    (remaining output : ThinNextWord) :
    let row := (steinerForestOriginalRoundArrivalWord demand).map Sum.inr
    ThinNextRun (steinerUnaryThinNextArrivalStart (row++remaining) output)
      (steinerUnaryThinNextArrivalHalted remaining (row++output)) (4*n+2) := by
  intro row
  let left := thinNextField demand.1.val
  let right := thinNextField demand.2.val
  have rowExact : row = left++right := thinNextRow demand
  have nonempty : (row++remaining).head?.isSome = true := by
    rw [rowExact]
    simp [left,thinNextField,List.head?_append,List.head?_replicate]
  have start : ThinNextRun (steinerUnaryThinNextArrivalStart (row++remaining) output)
      (thinNextCfg (some .first) (left++(right++remaining)) [] output) 1 := by
    refine ⟨⟨1,?_⟩,le_rfl⟩
    change some (TM2.stepAux (thinNextProgram .inspect) none (thinNextTapes (row++remaining) [] output)) = _
    have queue : thinNextTapes (row++remaining) [] output 0=row++remaining := rfl
    simp only [thinNextProgram,TM2.stepAux,queue,nonempty,Bool.cond_true]
    rw [rowExact,List.append_assoc]
    rfl
  have first := thinNextFieldRun .first .second demand.1.val (right++remaining) [] output rfl
  have second := thinNextFieldRun .second .restore demand.2.val remaining left.reverse output rfl
  rw [List.append_nil] at first
  have flipped : right.reverse++left.reverse=row.reverse := by rw [rowExact,List.reverse_append]
  rw [flipped] at second
  have done := thinNextThen (thinNextThen (thinNextThen start first) second)
    (thinNextRestoreRun remaining row output)
  have size := steinerForestOriginalRoundArrivalWord_length demand
  have length : row.length ≤ 2*n := by
    simp only [row,List.length_map,size]
    have source := demand.1.isLt
    have target := demand.2.isLt
    omega
  have within : 1+(demand.1.val+1)+(demand.2.val+1)+(row.length+1) ≤ 4*n+2 := by
    have exactLength : row.length = demand.1.val+demand.2.val+2 := by
      simp only [row,List.length_map,size]
    omega
  exact ⟨done.toEvalsTo,done.steps_le_m.trans within⟩

/-- An empty physical arrival queue halts without reading the output suffix. -/
def steinerUnaryThinNextArrivalMachine_empty (output : ThinNextWord) :
    ThinNextRun (steinerUnaryThinNextArrivalStart [] output) (steinerUnaryThinNextArrivalHalted [] output) 1 :=
  ⟨⟨1,rfl⟩,le_rfl⟩

end OnlineReachabilityPreservers
