import OnlineReachabilityPreservers.SteinerFixedSeedWordsMachine

/-! Read one bounded index with exact finite-tape rejection sampling. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev SeedRejectSymbol := SteinerSeedWordsSymbol
private abbrev SeedRejectFlag := Option Bool

private def seedRejectCompare (prior : SeedRejectFlag) (proposal bound : Bool) : SeedRejectFlag :=
  match prior with
  | some decision => some decision
  | none => if proposal = bound then none else some proposal

private def seedRejectCompareWords (state : SeedRejectFlag) : List Bool → List Bool → SeedRejectFlag
  | p::proposal,b::bound => seedRejectCompareWords (seedRejectCompare state p b) proposal bound
  | _,_ => state

private theorem seedRejectCompareWords_decided (decision : Bool) (proposal bound : List Bool) :
    seedRejectCompareWords (some decision) proposal bound = some decision := by
  induction proposal generalizing bound with
  | nil => cases bound <;> rfl
  | cons head rest ih =>
    cases bound with
    | nil => rfl
    | cons b bs => exact ih bs

private theorem seedRejectHighBit {w : ℕ} (word : Fin (w+1) → Bool) :
    (uniformBitsEquiv (w+1) word).val =
      (if word 0 then 2^w else 0)+(uniformBitsEquiv w (fun i => word i.succ)).val := by
  change (uniformBitsEquiv w (fun i => word i.succ)).val+2^w*(finTwoEquiv.symm (word 0)).val = _
  cases bit : word 0 <;> simp [finTwoEquiv,Nat.add_comm]

private theorem seedRejectCompareWords_gt {w : ℕ} (proposal bound : Fin w → Bool) :
    seedRejectCompareWords none (List.ofFn proposal) (List.ofFn bound) = some true ↔
      (uniformBitsEquiv w bound).val < (uniformBitsEquiv w proposal).val := by
  induction w with
  | zero => simp [List.ofFn_zero,seedRejectCompareWords]
  | succ w ih =>
    have p := (uniformBitsEquiv w (fun i => proposal i.succ)).isLt
    have b := (uniformBitsEquiv w (fun i => bound i.succ)).isLt
    rw [seedRejectHighBit proposal,seedRejectHighBit bound,List.ofFn_succ,List.ofFn_succ,seedRejectCompareWords]
    cases hp : proposal 0 <;> cases hb : bound 0 <;>
      simp_all [seedRejectCompare,seedRejectCompareWords_decided] <;> omega

private def seedRejectLimit {N : ℕ} (_positive : 0 < N) : Fin (uniformProposalWidth N) → Bool :=
  (uniformBitsEquiv _).symm ⟨N-1,Nat.lt_size_self (N-1)⟩

private theorem seedRejectLimitCompare {N : ℕ} (positive : 0 < N) (proposal : Fin (uniformProposalWidth N) → Bool) :
    seedRejectCompareWords none (List.ofFn proposal) (List.ofFn (seedRejectLimit positive)) = some true ↔
      ¬ (uniformBitsEquiv _ proposal).val < N := by
  rw [seedRejectCompareWords_gt]
  have limit : (uniformBitsEquiv _ (seedRejectLimit positive)).val = N-1 := by
    simp only [seedRejectLimit,Equiv.apply_symm_apply]
  rw [limit]
  omega

private def seedRejectBit (bit : Bool) : SeedRejectSymbol := Sum.inr (some bit)
private def seedRejectMarker : SeedRejectSymbol := Sum.inr none
private def seedRejectEnd : SeedRejectSymbol := Sum.inl false
private def seedRejectMarkers (n : ℕ) : List SeedRejectSymbol := List.replicate n seedRejectMarker

private inductive SeedRejectLabel where
  | start | loadLimit | restoreLimit | compare | failedAttempt | eraseLimit
  | outputCount | outputWord | rejectInput | rejectLimit | rejectUsed | rejectWord | rejectCount
  deriving DecidableEq

private instance : Fintype SeedRejectLabel where
  elems := {.start,.loadLimit,.restoreLimit,.compare,.failedAttempt,.eraseLimit,.outputCount,.outputWord,
    .rejectInput,.rejectLimit,.rejectUsed,.rejectWord,.rejectCount}
  complete label := by cases label <;> decide

private abbrev SeedRejectRegister := Option SeedRejectSymbol × Option SeedRejectSymbol × SeedRejectFlag
private abbrev SeedRejectCode := StackMachineTag.Program (Fin 5) SeedRejectSymbol SeedRejectLabel SeedRejectRegister

private def seedRejectInitial : SeedRejectRegister := (none,none,none)
private def seedRejectNext (label : SeedRejectLabel) : SeedRejectCode :=
  load (fun _ => seedRejectInitial) (goto fun _ => label)
private def seedRejectStop : SeedRejectCode := load (fun _ => seedRejectInitial) halt

private def seedRejectPop (slot : Fin 5) (rest : SeedRejectCode) : SeedRejectCode :=
  pop slot (fun r seen => (seen,r.2)) rest
private def seedRejectPopBit (rest : SeedRejectCode) : SeedRejectCode :=
  pop 0 (fun r seen => (r.1,seen,r.2.2)) rest
private def seedRejectKeep (slot : Fin 5) (rest : SeedRejectCode) : SeedRejectCode :=
  push slot (fun r => r.1.getD seedRejectMarker) rest
private def seedRejectDiscard (slot : Fin 5) (again : SeedRejectLabel) (finish : SeedRejectCode) : SeedRejectCode :=
  seedRejectPop slot <| branch (fun r => r.1.isSome) (seedRejectNext again) finish
private def seedRejectCopy (src dest : Fin 5) (again : SeedRejectLabel) (finish : SeedRejectCode) : SeedRejectCode :=
  seedRejectPop src <| branch (fun r => r.1.isSome) (seedRejectKeep dest (seedRejectNext again)) finish

private def seedRejectAdvance (r : SeedRejectRegister) : SeedRejectRegister :=
  match r.1,r.2.1 with
  | some (Sum.inr (some bound)),some (Sum.inr (some bit)) => (none,none,seedRejectCompare r.2.2 bit bound)
  | _,_ => (none,none,r.2.2)

private def seedRejectProgram : SeedRejectLabel → SeedRejectCode
  | .start => seedRejectPop 0 <| branch (fun r => r.1 == some (Sum.inl true))
      (seedRejectNext .loadLimit) (seedRejectNext .rejectInput)
  | .loadLimit => seedRejectPop 0 <| branch (fun r => r.1.isSome && r.1 != some seedRejectMarker)
      (seedRejectKeep 2 (seedRejectNext .loadLimit)) (seedRejectNext .restoreLimit)
  | .restoreLimit => seedRejectCopy 2 1 .restoreLimit (seedRejectNext .compare)
  | .compare => seedRejectPop 1 <| branch (fun r => r.1.isSome)
      (seedRejectPopBit <| branch (fun r => r.2.1.isSome)
        (seedRejectKeep 2 <| push 3 (fun r => r.2.1.getD seedRejectMarker) <|
          load seedRejectAdvance (goto fun _ => .compare))
        (seedRejectNext .rejectLimit))
      (branch (fun r => r.2.2 == some true)
        (push 4 (fun _ => seedRejectMarker) (seedRejectNext .failedAttempt))
        (push 0 (fun _ => seedRejectEnd) (seedRejectNext .eraseLimit)))
  | .failedAttempt => seedRejectDiscard 3 .failedAttempt (seedRejectNext .restoreLimit)
  | .eraseLimit => seedRejectDiscard 2 .eraseLimit (seedRejectNext .outputCount)
  | .outputCount => seedRejectCopy 4 0 .outputCount
      (push 0 (fun _ => seedRejectMarker) (seedRejectNext .outputWord))
  | .outputWord => seedRejectCopy 3 0 .outputWord seedRejectStop
  | .rejectInput => seedRejectDiscard 0 .rejectInput seedRejectStop
  | .rejectLimit => seedRejectDiscard 1 .rejectLimit (seedRejectNext .rejectUsed)
  | .rejectUsed => seedRejectDiscard 2 .rejectUsed (seedRejectNext .rejectWord)
  | .rejectWord => seedRejectDiscard 3 .rejectWord (seedRejectNext .rejectCount)
  | .rejectCount => seedRejectDiscard 4 .rejectCount seedRejectStop

/-- Compare each successive proposal with the prepared upper limit.
Successful output contains the exact word, rejected-attempt count, and unread suffix. -/
abbrev steinerSeedRejectionMachine : FinTM2 where
  K := Fin 5
  k₀ := 0
  k₁ := 0
  Γ _ := SeedRejectSymbol
  Λ := SeedRejectLabel
  main := .start
  σ := SeedRejectRegister
  initialState := seedRejectInitial
  m := seedRejectProgram

/-- The nonempty range is supplied by its canonical fixed-width upper
limit, the word for N−1. The initial tag also encodes an empty range. -/
def encodeSteinerSeedRejection (request : ℕ × List Bool) : List SeedRejectSymbol :=
  let (N,bits) := request
  if positive : 0 < N then
    Sum.inl true :: ((List.ofFn (seedRejectLimit positive)).map seedRejectBit ++ seedRejectMarker :: bits.map seedRejectBit)
  else Sum.inl false :: bits.map seedRejectBit

private def seedRejectOutput {N : ℕ} (index : Fin N) (rejected : ℕ) (tail : List Bool) : List SeedRejectSymbol :=
  let word := (uniformBitsEquiv (uniformProposalWidth N)).symm
      ⟨index.val,index.isLt.trans_le (uniformProposalSize_bounds (Nat.zero_lt_of_lt index.isLt)).1⟩
  (List.ofFn word).map seedRejectBit ++ seedRejectMarker ::
    (seedRejectMarkers rejected ++ seedRejectEnd :: tail.map seedRejectBit)

/-- Encode the source decoder's first index and rejection count, or
the empty word on exhaustion or an empty range. -/
def steinerSeedRejectionAnswer (request : ℕ × List Bool) : List SeedRejectSymbol :=
  ((consumeFairIndex request.1 request.2).map (fun ((index,rejected),tail) => seedRejectOutput index rejected tail)).getD []

private def seedRejectTapes (input limit used proposal rejected : List SeedRejectSymbol) : Fin 5 → List SeedRejectSymbol :=
  ![input,limit,used,proposal,rejected]

private def seedRejectCfg (label : Option SeedRejectLabel) (flag : SeedRejectFlag)
    (input limit used proposal rejected : List SeedRejectSymbol) : steinerSeedRejectionMachine.Cfg :=
  ⟨label,(none,none,flag),seedRejectTapes input limit used proposal rejected⟩

private abbrev SeedRejectRun (a b : steinerSeedRejectionMachine.Cfg) (time : ℕ) :=
  EvalsToInTime steinerSeedRejectionMachine.step a (some b) time

private def seedRejectOne {a b : steinerSeedRejectionMachine.Cfg}
    (move : steinerSeedRejectionMachine.step a = some b) : SeedRejectRun a b 1 := ⟨⟨1,move⟩,le_rfl⟩

private def seedRejectThen {a b c : steinerSeedRejectionMachine.Cfg} {x y : ℕ}
    (first : SeedRejectRun a b x) (next : SeedRejectRun b c y) : SeedRejectRun a c (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ first next

private def seedRejectRelax {a b : steinerSeedRejectionMachine.Cfg} {x y : ℕ}
    (trace : SeedRejectRun a b x) (time : x ≤ y) : SeedRejectRun a b y :=
  ⟨trace.toEvalsTo,trace.steps_le_m.trans time⟩

private theorem seedRejectUpdate0 (input limit used proposal rejected fresh : List SeedRejectSymbol) :
    Function.update (seedRejectTapes input limit used proposal rejected) 0 fresh = seedRejectTapes fresh limit used proposal rejected := by
  funext i
  fin_cases i <;> simp [seedRejectTapes,Function.update]

private theorem seedRejectUpdate1 (input limit used proposal rejected fresh : List SeedRejectSymbol) :
    Function.update (seedRejectTapes input limit used proposal rejected) 1 fresh = seedRejectTapes input fresh used proposal rejected := by
  funext i
  fin_cases i <;> simp [seedRejectTapes,Function.update]

private theorem seedRejectUpdate2 (input limit used proposal rejected fresh : List SeedRejectSymbol) :
    Function.update (seedRejectTapes input limit used proposal rejected) 2 fresh = seedRejectTapes input limit fresh proposal rejected := by
  funext i
  fin_cases i <;> simp [seedRejectTapes,Function.update]

private theorem seedRejectUpdate3 (input limit used proposal rejected fresh : List SeedRejectSymbol) :
    Function.update (seedRejectTapes input limit used proposal rejected) 3 fresh = seedRejectTapes input limit used fresh rejected := by
  funext i
  fin_cases i <;> simp [seedRejectTapes,Function.update]

private theorem seedRejectUpdate4 (input limit used proposal rejected fresh : List SeedRejectSymbol) :
    Function.update (seedRejectTapes input limit used proposal rejected) 4 fresh = seedRejectTapes input limit used proposal fresh := by
  funext i
  fin_cases i <;> simp [seedRejectTapes,Function.update]

private def seedRejectMove
    (start : List SeedRejectSymbol → List SeedRejectSymbol → steinerSeedRejectionMachine.Cfg)
    (finish : List SeedRejectSymbol → steinerSeedRejectionMachine.Cfg)
    (step : ∀ symbol src dst, steinerSeedRejectionMachine.step (start (symbol::src) dst) = some (start src (symbol::dst)))
    (last : ∀ dst, steinerSeedRejectionMachine.step (start [] dst) = some (finish dst))
    (src dst : List SeedRejectSymbol) :
    SeedRejectRun (start src dst) (finish (src.reverse++dst)) (src.length+1) := by
  induction src generalizing dst with
  | nil => exact seedRejectOne (last dst)
  | cons symbol src ih =>
    simpa only [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,Nat.add_left_comm] using
      seedRejectThen (seedRejectOne (step symbol src dst)) (ih (symbol::dst))

private def seedRejectErase
    (start : List SeedRejectSymbol → steinerSeedRejectionMachine.Cfg)
    (finish : steinerSeedRejectionMachine.Cfg)
    (step : ∀ symbol src, steinerSeedRejectionMachine.step (start (symbol::src)) = some (start src))
    (last : steinerSeedRejectionMachine.step (start []) = some finish) (src : List SeedRejectSymbol) :
    SeedRejectRun (start src) finish (src.length+1) := by
  induction src with
  | nil => exact seedRejectOne last
  | cons symbol src ih =>
    simpa only [List.length_cons,Nat.add_left_comm] using seedRejectThen (seedRejectOne (step symbol src)) ih

private def seedRejectLoadLimit (bound bits : List Bool) (saved : List SeedRejectSymbol) :
    SeedRejectRun (seedRejectCfg (some .loadLimit) none
      (bound.map seedRejectBit++seedRejectMarker::bits.map seedRejectBit) [] saved [] [])
      (seedRejectCfg (some .restoreLimit) none (bits.map seedRejectBit) [] ((bound.map seedRejectBit).reverse++saved) [] [])
      (bound.length+1) := by
  induction bound generalizing saved with
  | nil =>
    apply seedRejectOne
    simp only [FinTM2.step,steinerSeedRejectionMachine,seedRejectCfg,TM2.step,TM2.stepAux,seedRejectProgram,
      seedRejectPop,seedRejectNext,seedRejectUpdate0,List.map_nil,List.nil_append,List.reverse_nil]
    rfl
  | cons bit bound ih =>
    have move : steinerSeedRejectionMachine.step (seedRejectCfg (some .loadLimit) none
          (seedRejectBit bit::(bound.map seedRejectBit++seedRejectMarker::bits.map seedRejectBit)) [] saved [] []) =
        some (seedRejectCfg (some .loadLimit) none
          (bound.map seedRejectBit++seedRejectMarker::bits.map seedRejectBit) [] (seedRejectBit bit::saved) [] []) := by
      simp only [FinTM2.step,steinerSeedRejectionMachine,seedRejectCfg,TM2.step,TM2.stepAux,seedRejectProgram,
        seedRejectPop,seedRejectKeep,seedRejectNext,seedRejectUpdate0,seedRejectUpdate2]
      rfl
    simpa only [List.map_cons,List.cons_append,List.reverse_cons,List.append_assoc,List.singleton_append,List.nil_append,
      List.length_cons,Nat.add_left_comm,Nat.add_assoc] using seedRejectThen (seedRejectOne move) (ih (seedRejectBit bit::saved))

private def seedRejectRestoreLimit (bits limit used rejected : List SeedRejectSymbol) :
    SeedRejectRun (seedRejectCfg (some .restoreLimit) none bits limit used [] rejected)
      (seedRejectCfg (some .compare) none bits (used.reverse++limit) [] [] rejected) (used.length+1) := by
  refine seedRejectMove (fun src dst => seedRejectCfg (some .restoreLimit) none bits dst src [] rejected)
    (fun dst => seedRejectCfg (some .compare) none bits dst [] [] rejected) ?_ ?_ used limit
  · intro symbol src dst
    simp only [FinTM2.step,steinerSeedRejectionMachine,seedRejectCfg,TM2.step,TM2.stepAux,seedRejectProgram,
      seedRejectCopy,seedRejectPop,seedRejectKeep,seedRejectNext,seedRejectUpdate2,seedRejectUpdate1]
    rfl
  · intro dst
    simp only [FinTM2.step,steinerSeedRejectionMachine,seedRejectCfg,TM2.step,TM2.stepAux,seedRejectProgram,
      seedRejectCopy,seedRejectPop,seedRejectKeep,seedRejectNext,seedRejectUpdate2]
    rfl

private def seedRejectScan (word bound : List Bool) (same : word.length = bound.length) (tail left : List Bool)
    (flag : SeedRejectFlag) (used proposal rejected : List SeedRejectSymbol) :
    SeedRejectRun (seedRejectCfg (some .compare) flag ((word++tail).map seedRejectBit) ((bound++left).map seedRejectBit)
      used proposal rejected)
      (seedRejectCfg (some .compare) (seedRejectCompareWords flag word bound) (tail.map seedRejectBit) (left.map seedRejectBit)
        ((bound.map seedRejectBit).reverse++used) ((word.map seedRejectBit).reverse++proposal) rejected)
      word.length := by
  induction word generalizing bound flag used proposal with
  | nil =>
    have empty : bound = [] := List.length_eq_zero_iff.mp same.symm
    subst bound
    exact ⟨⟨0,rfl⟩,le_rfl⟩
  | cons p word ih =>
    cases bound with
    | nil => simp at same
    | cons b bound =>
      have step : steinerSeedRejectionMachine.step (seedRejectCfg (some .compare) flag
            (seedRejectBit p::((word++tail).map seedRejectBit))
            (seedRejectBit b::((bound++left).map seedRejectBit)) used proposal rejected) =
          some (seedRejectCfg (some .compare) (seedRejectCompare flag p b) ((word++tail).map seedRejectBit)
            ((bound++left).map seedRejectBit) (seedRejectBit b::used) (seedRejectBit p::proposal) rejected) := by
        simp only [FinTM2.step,steinerSeedRejectionMachine,seedRejectCfg,TM2.step,TM2.stepAux,seedRejectProgram,
          seedRejectPop,seedRejectPopBit,seedRejectKeep,seedRejectNext,seedRejectUpdate1,seedRejectUpdate0,seedRejectUpdate2,seedRejectUpdate3]
        rfl
      have matched : word.length = bound.length := by simpa only [List.length_cons,Nat.add_right_cancel_iff] using same
      simpa only [List.cons_append,List.map_cons,List.reverse_cons,List.append_assoc,List.singleton_append,List.nil_append,
        List.length_cons,Nat.add_comm,seedRejectCompareWords] using
        seedRejectThen (seedRejectOne step) (ih bound matched (seedRejectCompare flag p b) (seedRejectBit b::used) (seedRejectBit p::proposal))

private def seedRejectRetry (input limit proposal : List SeedRejectSymbol) (rejected : ℕ) :
    SeedRejectRun (seedRejectCfg (some .compare) (some true) input [] limit proposal (seedRejectMarkers rejected))
      (seedRejectCfg (some .compare) none input limit.reverse [] [] (seedRejectMarkers (rejected+1)))
      (proposal.length+limit.length+3) := by
  have fail : steinerSeedRejectionMachine.step (seedRejectCfg (some .compare) (some true)
        input [] limit proposal (seedRejectMarkers rejected)) =
      some (seedRejectCfg (some .failedAttempt) none input [] limit proposal (seedRejectMarkers (rejected+1))) := by
    simp only [FinTM2.step,steinerSeedRejectionMachine,seedRejectCfg,TM2.step,TM2.stepAux,seedRejectProgram,
      seedRejectPop,seedRejectNext,seedRejectUpdate1,seedRejectUpdate4]
    rfl
  have erase : SeedRejectRun (seedRejectCfg (some .failedAttempt) none input [] limit proposal (seedRejectMarkers (rejected+1)))
      (seedRejectCfg (some .restoreLimit) none input [] limit [] (seedRejectMarkers (rejected+1))) (proposal.length+1) := by
    refine seedRejectErase (fun w => seedRejectCfg (some .failedAttempt) none input [] limit w (seedRejectMarkers (rejected+1)))
      _ ?_ ?_ proposal
    · intro symbol src
      simp only [FinTM2.step,steinerSeedRejectionMachine,seedRejectCfg,TM2.step,TM2.stepAux,seedRejectProgram,
        seedRejectDiscard,seedRejectPop,seedRejectNext,seedRejectUpdate3]
      rfl
    · simp only [FinTM2.step,steinerSeedRejectionMachine,seedRejectCfg,TM2.step,TM2.stepAux,seedRejectProgram,
        seedRejectDiscard,seedRejectPop,seedRejectNext,seedRejectUpdate3]
      rfl
  have restore := seedRejectRestoreLimit input [] limit (seedRejectMarkers (rejected+1))
  rw [List.append_nil] at restore
  exact seedRejectRelax (seedRejectThen (seedRejectThen (seedRejectOne fail) erase) restore) (by omega)

private def seedRejectAccept (input limit proposal : List SeedRejectSymbol) (rejected : ℕ) (flag : SeedRejectFlag)
    (accepted : flag ≠ some true) :
    SeedRejectRun (seedRejectCfg (some .compare) flag input [] limit proposal (seedRejectMarkers rejected))
      (seedRejectCfg none none
        (proposal.reverse++seedRejectMarker::(seedRejectMarkers rejected++seedRejectEnd::input)) [] [] [] [])
      (limit.length+rejected+proposal.length+4) := by
  have endStep : steinerSeedRejectionMachine.step (seedRejectCfg (some .compare) flag
        input [] limit proposal (seedRejectMarkers rejected)) =
      some (seedRejectCfg (some .eraseLimit) none (seedRejectEnd::input) [] limit proposal (seedRejectMarkers rejected)) := by
    cases flag with
    | none =>
      simp only [FinTM2.step,steinerSeedRejectionMachine,seedRejectCfg,TM2.step,TM2.stepAux,seedRejectProgram,
        seedRejectPop,seedRejectNext,seedRejectUpdate1,seedRejectUpdate0]
      rfl
    | some flag =>
      cases flag
      · simp only [FinTM2.step,steinerSeedRejectionMachine,seedRejectCfg,TM2.step,TM2.stepAux,seedRejectProgram,
          seedRejectPop,seedRejectNext,seedRejectUpdate1,seedRejectUpdate0]
        rfl
      · exact False.elim (accepted rfl)
  have erase : SeedRejectRun (seedRejectCfg (some .eraseLimit) none (seedRejectEnd::input) [] limit proposal (seedRejectMarkers rejected))
      (seedRejectCfg (some .outputCount) none (seedRejectEnd::input) [] [] proposal (seedRejectMarkers rejected)) (limit.length+1) := by
    refine seedRejectErase (fun w => seedRejectCfg (some .eraseLimit) none (seedRejectEnd::input) [] w proposal (seedRejectMarkers rejected))
      _ ?_ ?_ limit
    · intro symbol src
      simp only [FinTM2.step,steinerSeedRejectionMachine,seedRejectCfg,TM2.step,TM2.stepAux,seedRejectProgram,
        seedRejectDiscard,seedRejectPop,seedRejectNext,seedRejectUpdate2]
      rfl
    · simp only [FinTM2.step,steinerSeedRejectionMachine,seedRejectCfg,TM2.step,TM2.stepAux,seedRejectProgram,
        seedRejectDiscard,seedRejectPop,seedRejectNext,seedRejectUpdate2]
      rfl
  have count : SeedRejectRun
      (seedRejectCfg (some .outputCount) none (seedRejectEnd::input) [] [] proposal (seedRejectMarkers rejected))
      (seedRejectCfg (some .outputWord) none (seedRejectMarker::(seedRejectMarkers rejected++seedRejectEnd::input)) [] [] proposal []) (rejected+1) := by
    have run := seedRejectMove (fun src dst => seedRejectCfg (some .outputCount) none dst [] [] proposal src)
      (fun dst => seedRejectCfg (some .outputWord) none (seedRejectMarker::dst) [] [] proposal []) ?_ ?_
      (seedRejectMarkers rejected) (seedRejectEnd::input)
    · simpa only [seedRejectMarkers,List.reverse_replicate,List.length_replicate] using run
    · intro symbol src dst
      simp only [FinTM2.step,steinerSeedRejectionMachine,seedRejectCfg,TM2.step,TM2.stepAux,seedRejectProgram,
        seedRejectCopy,seedRejectPop,seedRejectKeep,seedRejectNext,seedRejectUpdate4,seedRejectUpdate0]
      rfl
    · intro dst
      simp only [FinTM2.step,steinerSeedRejectionMachine,seedRejectCfg,TM2.step,TM2.stepAux,seedRejectProgram,
        seedRejectCopy,seedRejectPop,seedRejectKeep,seedRejectNext,seedRejectUpdate4,seedRejectUpdate0]
      rfl
  have word : SeedRejectRun
      (seedRejectCfg (some .outputWord) none (seedRejectMarker::(seedRejectMarkers rejected++seedRejectEnd::input)) [] [] proposal [])
      (seedRejectCfg none none (proposal.reverse++seedRejectMarker::(seedRejectMarkers rejected++seedRejectEnd::input)) [] [] [] [])
      (proposal.length+1) := by
    refine seedRejectMove (fun src dst => seedRejectCfg (some .outputWord) none dst [] [] src [])
      (fun dst => seedRejectCfg none none dst [] [] [] []) ?_ ?_ proposal _
    · intro symbol src dst
      simp only [FinTM2.step,steinerSeedRejectionMachine,seedRejectCfg,TM2.step,TM2.stepAux,seedRejectProgram,
        seedRejectCopy,seedRejectPop,seedRejectKeep,seedRejectNext,seedRejectUpdate3,seedRejectUpdate0]
      rfl
    · intro dst
      simp only [FinTM2.step,steinerSeedRejectionMachine,seedRejectCfg,TM2.step,TM2.stepAux,seedRejectProgram,
        seedRejectCopy,seedRejectPop,seedRejectKeep,seedRejectNext,seedRejectStop,seedRejectUpdate3]
      rfl
  exact seedRejectRelax (seedRejectThen (seedRejectThen (seedRejectOne endStep) erase) (seedRejectThen count word)) (by omega)

private def seedRejectCleanup (limit used proposal rejected : List SeedRejectSymbol) :
    SeedRejectRun (seedRejectCfg (some .rejectLimit) none [] limit used proposal rejected)
      (seedRejectCfg none none [] [] [] [] []) (limit.length+used.length+proposal.length+rejected.length+4) := by
  have first : SeedRejectRun (seedRejectCfg (some .rejectLimit) none [] limit used proposal rejected)
      (seedRejectCfg (some .rejectUsed) none [] [] used proposal rejected) (limit.length+1) := by
    refine seedRejectErase (fun w => seedRejectCfg (some .rejectLimit) none [] w used proposal rejected) _ ?_ ?_ limit
    · intro symbol src
      simp only [FinTM2.step,steinerSeedRejectionMachine,seedRejectCfg,TM2.step,TM2.stepAux,seedRejectProgram,
        seedRejectDiscard,seedRejectPop,seedRejectNext,seedRejectUpdate1]
      rfl
    · simp only [FinTM2.step,steinerSeedRejectionMachine,seedRejectCfg,TM2.step,TM2.stepAux,seedRejectProgram,
        seedRejectDiscard,seedRejectPop,seedRejectNext,seedRejectUpdate1]
      rfl
  have second : SeedRejectRun (seedRejectCfg (some .rejectUsed) none [] [] used proposal rejected)
      (seedRejectCfg (some .rejectWord) none [] [] [] proposal rejected) (used.length+1) := by
    refine seedRejectErase (fun w => seedRejectCfg (some .rejectUsed) none [] [] w proposal rejected) _ ?_ ?_ used
    · intro symbol src
      simp only [FinTM2.step,steinerSeedRejectionMachine,seedRejectCfg,TM2.step,TM2.stepAux,seedRejectProgram,
        seedRejectDiscard,seedRejectPop,seedRejectNext,seedRejectUpdate2]
      rfl
    · simp only [FinTM2.step,steinerSeedRejectionMachine,seedRejectCfg,TM2.step,TM2.stepAux,seedRejectProgram,
        seedRejectDiscard,seedRejectPop,seedRejectNext,seedRejectUpdate2]
      rfl
  have third : SeedRejectRun (seedRejectCfg (some .rejectWord) none [] [] [] proposal rejected)
      (seedRejectCfg (some .rejectCount) none [] [] [] [] rejected) (proposal.length+1) := by
    refine seedRejectErase (fun w => seedRejectCfg (some .rejectWord) none [] [] [] w rejected) _ ?_ ?_ proposal
    · intro symbol src
      simp only [FinTM2.step,steinerSeedRejectionMachine,seedRejectCfg,TM2.step,TM2.stepAux,seedRejectProgram,
        seedRejectDiscard,seedRejectPop,seedRejectNext,seedRejectUpdate3]
      rfl
    · simp only [FinTM2.step,steinerSeedRejectionMachine,seedRejectCfg,TM2.step,TM2.stepAux,seedRejectProgram,
        seedRejectDiscard,seedRejectPop,seedRejectNext,seedRejectUpdate3]
      rfl
  have fourth : SeedRejectRun (seedRejectCfg (some .rejectCount) none [] [] [] [] rejected)
      (seedRejectCfg none none [] [] [] [] []) (rejected.length+1) := by
    refine seedRejectErase (fun w => seedRejectCfg (some .rejectCount) none [] [] [] [] w) _ ?_ ?_ rejected
    · intro symbol src
      simp only [FinTM2.step,steinerSeedRejectionMachine,seedRejectCfg,TM2.step,TM2.stepAux,seedRejectProgram,
        seedRejectDiscard,seedRejectPop,seedRejectNext,seedRejectStop,seedRejectUpdate4]
      rfl
    · simp only [FinTM2.step,steinerSeedRejectionMachine,seedRejectCfg,TM2.step,TM2.stepAux,seedRejectProgram,
        seedRejectDiscard,seedRejectPop,seedRejectNext,seedRejectStop,seedRejectUpdate4]
      rfl
  exact seedRejectRelax (seedRejectThen (seedRejectThen first second) (seedRejectThen third fourth)) (by omega)

private def seedRejectOutOfBits (flag : SeedRejectFlag) (b : Bool) (limit : List Bool)
    (used proposal rejected : List SeedRejectSymbol) :
    SeedRejectRun (seedRejectCfg (some .compare) flag [] ((b::limit).map seedRejectBit) used proposal rejected)
      (seedRejectCfg none none [] [] [] [] []) (limit.length+used.length+proposal.length+rejected.length+5) := by
  have move : steinerSeedRejectionMachine.step (seedRejectCfg (some .compare) flag
        [] ((b::limit).map seedRejectBit) used proposal rejected) =
      some (seedRejectCfg (some .rejectLimit) none [] (limit.map seedRejectBit) used proposal rejected) := by
    simp only [FinTM2.step,steinerSeedRejectionMachine,seedRejectCfg,TM2.step,TM2.stepAux,seedRejectProgram,
      seedRejectPop,seedRejectPopBit,seedRejectNext,seedRejectUpdate1,seedRejectUpdate0]
    rfl
  have all := seedRejectThen (seedRejectOne move) (seedRejectCleanup (limit.map seedRejectBit) used proposal rejected)
  simp only [List.length_map] at all
  exact seedRejectRelax all (by omega)

private def seedRejectShort (bits bound : List Bool) (rejected : ℕ) (short : bits.length < bound.length) :
    SeedRejectRun (seedRejectCfg (some .compare) none (bits.map seedRejectBit) (bound.map seedRejectBit)
      [] [] (seedRejectMarkers rejected)) (seedRejectCfg none none [] [] [] [] [])
      (2*bits.length+bound.length+rejected+5) := by
  let front := bound.take bits.length
  let rest := bound.drop bits.length
  have matched : bits.length = front.length := by simp [front,Nat.min_eq_left short.le]
  have join : front++rest = bound := List.take_append_drop _ _
  have stays : 0 < rest.length := by
    have len := congrArg List.length join
    rw [List.length_append,← matched] at len
    omega
  cases part : rest with
  | nil => simp [part] at stays
  | cons b other =>
    have read := seedRejectScan bits front matched [] rest none [] [] (seedRejectMarkers rejected)
    rw [List.append_nil,join] at read
    simp only [part,List.map_nil,List.append_nil] at read
    have cleanup := seedRejectOutOfBits (seedRejectCompareWords none bits front) b other
      (front.map seedRejectBit).reverse (bits.map seedRejectBit).reverse (seedRejectMarkers rejected)
    simp only [List.length_reverse,List.length_map,seedRejectMarkers,List.length_replicate,← matched] at cleanup
    have len := congrArg List.length join
    rw [List.length_append,← matched,part,List.length_cons] at len
    exact seedRejectRelax (seedRejectThen read cleanup) (by omega)

private def seedRejectSplit (width : ℕ) (bits : List Bool) (enough : width ≤ bits.length) :
    {p : (Fin width → Bool) × List Bool // bits = List.ofFn p.1++p.2} := by
  let taken := bits.take width
  have len : taken.length = width := by simp [taken,Nat.min_eq_left enough]
  let word : Fin width → Bool := fun i => taken.get (Fin.cast len.symm i)
  have prefixEq : List.ofFn word = taken := by
    apply List.ext_getElem
    · simp [len]
    · intro i a b
      simp [word,List.get_eq_getElem]
  exact ⟨(word,bits.drop width),(by change bits = List.ofFn word++bits.drop width; rw [prefixEq]; exact (List.take_append_drop _ _).symm)⟩

private theorem seedRejectReaderShort {N : ℕ} {bits : List Bool} (short : bits.length < uniformProposalWidth N) :
    consumeFairIndex N bits = none := by
  have noneWord : consumeFairWord (uniformProposalWidth N) bits = none := by
    cases read : consumeFairWord (uniformProposalWidth N) bits with
    | none => rfl
    | some data =>
      have len := (consumeFairWord_suffix read).1
      omega
  rw [consumeFairIndex,dite_eq_left (by omega : 0 < uniformProposalWidth N)]
  split
  · rfl
  · rename_i word rest successful
    rw [noneWord] at successful
    contradiction

private theorem seedRejectOutputWord {N : ℕ} (word : Fin (uniformProposalWidth N) → Bool)
    (admitted : (uniformBitsEquiv _ word).val < N) (r : ℕ) (tail : List Bool) :
    seedRejectOutput (⟨(uniformBitsEquiv _ word).val,admitted⟩ : Fin N) r tail =
      (List.ofFn word).map seedRejectBit ++ seedRejectMarker :: (seedRejectMarkers r++seedRejectEnd::tail.map seedRejectBit) := by
  unfold seedRejectOutput
  have codes : (⟨(uniformBitsEquiv _ word).val,_⟩ : Fin (2^uniformProposalWidth N)) = uniformBitsEquiv _ word := Fin.ext rfl
  simp only [codes,Equiv.symm_apply_apply]

private def seedRejectLoop {N : ℕ} (positive : 0 < N) (bits : List Bool) (rejected : ℕ) :
    let width := uniformProposalWidth N
    let bound := (List.ofFn (seedRejectLimit positive)).map seedRejectBit
    let result := ((consumeFairIndex N bits).map (fun ((index,k),tail) => seedRejectOutput index (rejected+k) tail)).getD []
    SeedRejectRun (seedRejectCfg (some .compare) none (bits.map seedRejectBit) bound [] [] (seedRejectMarkers rejected))
      (seedRejectCfg none none result [] [] [] []) (7*bits.length+3*width+rejected+9) := by
  dsimp only
  let width := uniformProposalWidth N
  let limit := List.ofFn (seedRejectLimit positive)
  by_cases enough : width ≤ bits.length
  · obtain ⟨⟨proposal,tail⟩,split⟩ := seedRejectSplit width bits enough
    change bits = List.ofFn proposal++tail at split
    rw [split,consumeFairIndex_ofFn positive]
    dsimp only
    have matched : (List.ofFn proposal).length = limit.length := by simp [limit,width]
    have compare := seedRejectScan (List.ofFn proposal) limit matched tail [] none [] [] (seedRejectMarkers rejected)
    simp only [List.append_nil,List.map_nil,List.length_ofFn] at compare
    let flag := seedRejectCompareWords none (List.ofFn proposal) limit
    have decision : flag = some true ↔ ¬ (uniformBitsEquiv width proposal).val < N := seedRejectLimitCompare positive proposal
    by_cases accepted : (uniformBitsEquiv width proposal).val < N
    · rw [dite_eq_left accepted]
      simp only [Option.map_some,Option.getD_some,Nat.add_zero,seedRejectOutputWord]
      have decideFlag : flag ≠ some true := fun eq => decision.mp eq accepted
      have finish := seedRejectAccept (tail.map seedRejectBit) (limit.map seedRejectBit).reverse (List.ofFn proposal |>.map seedRejectBit).reverse
        rejected flag decideFlag
      simp only [List.reverse_reverse,List.length_reverse,List.length_map,List.length_ofFn,limit] at finish
      have all := seedRejectThen compare finish
      refine seedRejectRelax all ?_
      simp only [List.length_append,List.length_ofFn]
      omega
    · rw [dite_eq_right accepted]
      have widthPos : 0 < width := by
        by_contra zero
        have a := (uniformBitsEquiv width proposal).isLt
        have widthZero : width = 0 := by omega
        have one : 2^width ≤ 1 := by simp [widthZero]
        exact accepted (lt_of_le_of_lt (Nat.lt_one_iff.mp (a.trans_le one)).le positive)
      have flagReject : flag = some true := decision.mpr accepted
      change SeedRejectRun _ (seedRejectCfg (some .compare) flag (tail.map seedRejectBit) [] (limit.map seedRejectBit).reverse
        (List.ofFn proposal |>.map seedRejectBit).reverse (seedRejectMarkers rejected)) _ at compare
      rw [flagReject] at compare
      have retry := seedRejectRetry (tail.map seedRejectBit) (limit.map seedRejectBit).reverse
        (List.ofFn proposal |>.map seedRejectBit).reverse rejected
      simp only [List.reverse_reverse,List.length_reverse,List.length_map,List.length_ofFn,limit] at retry
      have next := seedRejectLoop positive tail (rejected+1)
      have all := seedRejectThen (seedRejectThen compare retry) next
      have fit : width+(width+width+3)+(7*tail.length+3*width+(rejected+1)+9) ≤
          7*(List.ofFn proposal++tail).length+3*width+rejected+9 := by
        simp only [List.length_append,List.length_ofFn]
        omega
      have run := seedRejectRelax all fit
      cases decoded : consumeFairIndex N tail with
      | none => simpa only [decoded,Option.map_none,Option.getD_none] using run
      | some value =>
        rcases value with ⟨⟨index,k⟩,suffix⟩
        simpa only [decoded,Option.map_some,Option.getD_some,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using run
  · have short : bits.length < width := Nat.lt_of_not_ge enough
    rw [seedRejectReaderShort short]
    have boundLen : bits.length < limit.length := by simpa only [limit,List.length_ofFn] using short
    have finish := seedRejectShort bits limit rejected boundLen
    simp only [limit,List.length_ofFn] at finish
    refine seedRejectRelax finish ?_
    change 2*bits.length+width+rejected+5 ≤ 7*bits.length+3*width+rejected+9
    omega
termination_by bits.length
decreasing_by
  rw [split,List.length_append,List.length_ofFn]
  omega

private def seedRejectPrepare (limit bits : List Bool) :
    SeedRejectRun (seedRejectCfg (some .start) none
      (Sum.inl true::(limit.map seedRejectBit++seedRejectMarker::bits.map seedRejectBit)) [] [] [] [])
      (seedRejectCfg (some .compare) none (bits.map seedRejectBit) (limit.map seedRejectBit) [] [] [])
      (2*limit.length+3) := by
  have begin : steinerSeedRejectionMachine.step (seedRejectCfg (some .start) none
        (Sum.inl true::(limit.map seedRejectBit++seedRejectMarker::bits.map seedRejectBit)) [] [] [] []) =
      some (seedRejectCfg (some .loadLimit) none
        (limit.map seedRejectBit++seedRejectMarker::bits.map seedRejectBit) [] [] [] []) := by
    simp only [FinTM2.step,steinerSeedRejectionMachine,seedRejectCfg,TM2.step,TM2.stepAux,seedRejectProgram,
      seedRejectPop,seedRejectNext,seedRejectUpdate0]
    rfl
  have load := seedRejectLoadLimit limit bits []
  simp only [List.append_nil] at load
  have restore := seedRejectRestoreLimit (bits.map seedRejectBit) [] (limit.map seedRejectBit).reverse []
  simp only [List.length_reverse,List.length_map,List.reverse_reverse,List.append_nil] at restore
  exact seedRejectRelax (seedRejectThen (seedRejectThen (seedRejectOne begin) load) restore) (by omega)

private def seedRejectEmpty (bits : List Bool) :
    SeedRejectRun (seedRejectCfg (some .start) none (Sum.inl false::bits.map seedRejectBit) [] [] [] [])
      (seedRejectCfg none none [] [] [] [] []) (bits.length+2) := by
  have begin : steinerSeedRejectionMachine.step (seedRejectCfg (some .start) none
        (Sum.inl false::bits.map seedRejectBit) [] [] [] []) =
      some (seedRejectCfg (some .rejectInput) none (bits.map seedRejectBit) [] [] [] []) := by
    simp only [FinTM2.step,steinerSeedRejectionMachine,seedRejectCfg,TM2.step,TM2.stepAux,seedRejectProgram,
      seedRejectPop,seedRejectNext,seedRejectUpdate0]
    rfl
  have clear : SeedRejectRun (seedRejectCfg (some .rejectInput) none (bits.map seedRejectBit) [] [] [] [])
      (seedRejectCfg none none [] [] [] [] []) ((bits.map seedRejectBit).length+1) := by
    refine seedRejectErase (fun input => seedRejectCfg (some .rejectInput) none input [] [] [] []) _ ?_ ?_ _
    · intro symbol remaining
      simp only [FinTM2.step,steinerSeedRejectionMachine,seedRejectCfg,TM2.step,TM2.stepAux,seedRejectProgram,
        seedRejectDiscard,seedRejectPop,seedRejectNext,seedRejectStop,seedRejectUpdate0]
      rfl
    · simp only [FinTM2.step,steinerSeedRejectionMachine,seedRejectCfg,TM2.step,TM2.stepAux,seedRejectProgram,
        seedRejectDiscard,seedRejectPop,seedRejectNext,seedRejectStop,seedRejectUpdate0]
      rfl
  have all := seedRejectThen (seedRejectOne begin) clear
  simp only [List.length_map] at all
  exact seedRejectRelax all (by omega)

private theorem seedRejectInit (input : List SeedRejectSymbol) :
    initList steinerSeedRejectionMachine input = seedRejectCfg (some .start) none input [] [] [] [] := by
  apply congrArg (fun stk : Fin 5 → List SeedRejectSymbol =>
    (⟨some .start,seedRejectInitial,stk⟩ : steinerSeedRejectionMachine.Cfg))
  funext i
  fin_cases i <;> rfl

private theorem seedRejectHalt (output : List SeedRejectSymbol) :
    haltList steinerSeedRejectionMachine output = seedRejectCfg none none output [] [] [] [] := by
  apply congrArg (fun stk : Fin 5 → List SeedRejectSymbol =>
    (⟨none,seedRejectInitial,stk⟩ : steinerSeedRejectionMachine.Cfg))
  funext i
  fin_cases i <;> rfl

/-- The native sampler agrees with the first accepted source index, its
rejection count, and remaining bits on every finite tape. -/
def steinerSeedRejectionMachine_run (request : ℕ × List Bool) :
    let input := encodeSteinerSeedRejection request
    TM2OutputsInTime steinerSeedRejectionMachine input (some (steinerSeedRejectionAnswer request)) (7*input.length) := by
  obtain ⟨N,bits⟩ := request
  change SeedRejectRun (initList steinerSeedRejectionMachine (encodeSteinerSeedRejection (N,bits)))
    (haltList steinerSeedRejectionMachine (steinerSeedRejectionAnswer (N,bits))) _
  rw [seedRejectInit,seedRejectHalt]
  by_cases positive : 0 < N
  · rw [encodeSteinerSeedRejection,dite_eq_left positive]
    let bound := List.ofFn (seedRejectLimit positive)
    have prepared := seedRejectPrepare bound bits
    have sample := seedRejectLoop positive bits 0
    simp only [Nat.zero_add,seedRejectMarkers,List.replicate_zero] at sample
    have all := seedRejectThen prepared sample
    refine seedRejectRelax all ?_
    change 2*bound.length+3+(7*bits.length+3*uniformProposalWidth N+0+9) ≤
      7*(Sum.inl true::(bound.map seedRejectBit++seedRejectMarker::bits.map seedRejectBit)).length
    simp only [bound,List.length_cons,List.length_append,List.length_map,List.length_ofFn]
    omega
  · have zero : N = 0 := by omega
    subst N
    rw [encodeSteinerSeedRejection,dite_eq_right positive]
    have noIndex : consumeFairIndex 0 bits = none := by rw [consumeFairIndex]; simp [uniformProposalWidth]
    simp only [steinerSeedRejectionAnswer,noIndex,Option.map_none,Option.getD_none]
    exact seedRejectRelax (seedRejectEmpty bits) (by simp only [List.length_cons,List.length_map]; omega)

/-- The total native runtime is linear in the encoded upper limit and tape. -/
noncomputable def steinerSeedRejectionMachine_polytime :
    TM2ComputableInPolyTime encodeSteinerSeedRejection id steinerSeedRejectionAnswer where
  tm := steinerSeedRejectionMachine
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time := Polynomial.C 7*Polynomial.X
  outputsFun request := by
    simpa only [Equiv.refl,List.map_id_fun,id_eq,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X] using
      steinerSeedRejectionMachine_run request

end OnlineReachabilityPreservers
