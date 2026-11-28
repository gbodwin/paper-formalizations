import OnlineReachabilityPreservers.SteinerUnaryArcMaskMachine
import OnlineReachabilityPreservers.SteinerUnaryGraphHopCodesMachine

/-! Produce the source decoder's canonical arc rows from the original graph. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev CanonArcSymbol := SteinerArcMaskSymbol
private abbrev CanonArcFlags := steinerUnaryGraphArcFlagsMachine
private abbrev CanonArcEnum := steinerUnaryArcEnumerationMachine
private abbrev CanonArcMask := steinerUnaryArcMaskMachine

private instance : Fintype CanonArcFlags.Λ := CanonArcFlags.ΛFin
private instance : Fintype CanonArcFlags.σ := CanonArcFlags.σFin
private instance : Fintype CanonArcEnum.Λ := CanonArcEnum.ΛFin
private instance : Fintype CanonArcEnum.σ := CanonArcEnum.σFin
private instance : Fintype CanonArcMask.Λ := CanonArcMask.ΛFin
private instance : Fintype CanonArcMask.σ := CanonArcMask.σFin

private inductive CanonArcLabel where
  | readCount | reloadCount | flags (label : CanonArcFlags.Λ)
  | archiveFlags | enumerationInput | enumerate (label : CanonArcEnum.Λ)
  | divider | transferFlags | mask (label : CanonArcMask.Λ)
  deriving Fintype

private abbrev CanonArcRegister := Option CanonArcSymbol × CanonArcFlags.σ × CanonArcEnum.σ × CanonArcMask.σ
private abbrev CanonArcCode := StackMachineTag.Program (Fin 10) CanonArcSymbol CanonArcLabel CanonArcRegister

private def canonArcTally : CanonArcSymbol := Sum.inr (some true)
private def canonArcCountEnd : CanonArcSymbol := Sum.inr none
private def canonArcMaskEnd : CanonArcSymbol := Sum.inr (some false)
private def canonArcInitial : CanonArcRegister := (none,CanonArcFlags.initialState,CanonArcEnum.initialState,CanonArcMask.initialState)

private def canonArcNext (label : CanonArcLabel) : CanonArcCode :=
  load (fun _ => canonArcInitial) (goto fun _ => label)
private def canonArcPop (slot : Fin 10) (rest : CanonArcCode) : CanonArcCode :=
  pop slot (fun _ seen => (seen,CanonArcFlags.initialState,CanonArcEnum.initialState,CanonArcMask.initialState)) rest
private def canonArcKeep (slot : Fin 10) (rest : CanonArcCode) : CanonArcCode :=
  push slot (fun r => r.1.getD canonArcMaskEnd) rest
private def canonArcCopy (src dst : Fin 10) (again : CanonArcLabel) (finish : CanonArcCode) : CanonArcCode :=
  canonArcPop src <| branch (fun r => r.1.isSome) (canonArcKeep dst (canonArcNext again)) finish

private def canonArcFlagSymbol : Option CanonArcSymbol → CanonArcSymbol
  | some (Sum.inr (some bit)) => Sum.inl bit
  | _ => Sum.inl false

private def canonArcRead : CanonArcSymbol → Option (Option Bool)
  | Sum.inr inner => some inner
  | _ => none

private def canonArcFlagsTag : StackMachineTag (Option Bool) CanonArcSymbol CanonArcFlags.Λ CanonArcLabel
    CanonArcFlags.σ CanonArcRegister where
  writeSymbol := Sum.inr
  readSymbol := canonArcRead
  writeLabel := .flags
  writeRegister r := (none,r,CanonArcEnum.initialState,CanonArcMask.initialState)
  readRegister r := r.2.1
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def canonArcEnumTag : StackMachineTag (Option Bool) CanonArcSymbol CanonArcEnum.Λ CanonArcLabel
    CanonArcEnum.σ CanonArcRegister where
  writeSymbol := Sum.inr
  readSymbol := canonArcRead
  writeLabel := .enumerate
  writeRegister r := (none,CanonArcFlags.initialState,r,CanonArcMask.initialState)
  readRegister r := r.2.2.1
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def canonArcMaskTag : StackMachineTag CanonArcSymbol CanonArcSymbol CanonArcMask.Λ CanonArcLabel
    CanonArcMask.σ CanonArcRegister where
  writeSymbol := id
  readSymbol := some
  writeLabel := .mask
  writeRegister r := (none,CanonArcFlags.initialState,CanonArcEnum.initialState,r)
  readRegister r := r.2.2.2
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def canonArcSlots (k : ℕ) (fits : k ≤ 8) : Fin k ↪ Fin 10 where
  toFun i := ⟨i.val,i.isLt.trans_le (fits.trans (by decide))⟩
  inj' := fun _ _ same => Fin.ext (congrArg (Fin.val : Fin 10 → ℕ) same)

private abbrev canonArcFlagsSlots := canonArcSlots 8 (by decide)
private abbrev canonArcEnumSlots := canonArcSlots 5 (by decide)
private abbrev canonArcMaskSlots := canonArcSlots 4 (by decide)

private def canonArcFlagsCode : CanonArcLabel → StackMachineTag.Program (Fin 8) CanonArcSymbol CanonArcLabel CanonArcRegister
  | .flags label => canonArcFlagsTag.returningStatement .archiveFlags (CanonArcFlags.m label)
  | _ => halt
private def canonArcEnumCode : CanonArcLabel → StackMachineTag.Program (Fin 5) CanonArcSymbol CanonArcLabel CanonArcRegister
  | .enumerate label => canonArcEnumTag.returningStatement .divider (CanonArcEnum.m label)
  | _ => halt
private def canonArcMaskCode : CanonArcLabel → StackMachineTag.Program (Fin 4) CanonArcSymbol CanonArcLabel CanonArcRegister
  | .mask label => canonArcMaskTag.statement (CanonArcMask.m label)
  | _ => halt

private def canonArcFlagsStart : CanonArcLabel := .flags CanonArcFlags.main
private def canonArcEnumStart : CanonArcLabel := .enumerate CanonArcEnum.main
private def canonArcMaskStart : CanonArcLabel := .mask CanonArcMask.main

private def canonArcProgram : CanonArcLabel → CanonArcCode
  | .readCount => canonArcPop 5 <| branch (fun r => r.1 == some canonArcTally)
      (canonArcKeep 0 (canonArcKeep 8 (canonArcNext .readCount)))
      (push 5 (fun _ => canonArcCountEnd) (canonArcNext .reloadCount))
  | .reloadCount => canonArcCopy 0 5 .reloadCount (canonArcNext canonArcFlagsStart)
  | .flags label => StackIndexEmbedding.statement canonArcFlagsSlots (canonArcFlagsCode (.flags label))
  | .archiveFlags => canonArcPop 4 <| branch (fun r => r.1.isSome)
      (push 9 (fun r => canonArcFlagSymbol r.1) (canonArcNext .archiveFlags))
      (canonArcNext .enumerationInput)
  | .enumerationInput => canonArcCopy 8 0 .enumerationInput (canonArcNext canonArcEnumStart)
  | .enumerate label => StackIndexEmbedding.statement canonArcEnumSlots (canonArcEnumCode (.enumerate label))
  | .divider => push 0 (fun _ => canonArcMaskEnd) (canonArcNext .transferFlags)
  | .transferFlags => canonArcCopy 9 0 .transferFlags (canonArcNext canonArcMaskStart)
  | .mask label => StackIndexEmbedding.statement canonArcMaskSlots (canonArcMaskCode (.mask label))

/-- Compute membership and pair enumeration from the original graph,
then filter the candidate rows on the native machine. -/
abbrev steinerUnaryCanonicalArcMachine : FinTM2 where
  K := Fin 10
  k₀ := 5
  k₁ := 0
  Γ _ := CanonArcSymbol
  Λ := CanonArcLabel
  main := .readCount
  σ := CanonArcRegister
  initialState := canonArcInitial
  m := canonArcProgram

/-- Unary arc rows in the inverse canonical source rank order. -/
def steinerUnaryCanonicalArcAnswer {n : ℕ} (rows : List (Fin n × Fin n)) : List CanonArcSymbol :=
  (encodeSteinerUnaryArcRows ((steinerPresentArcQueries rows.toFinset).map steinerUnaryArcValues)).map Sum.inr

private def canonArcTapes (word flags live count mask : List CanonArcSymbol) (i : Fin 10) : List CanonArcSymbol :=
  if i = 0 then word else if i = 4 then flags else if i = 5 then live
  else if i = 8 then count else if i = 9 then mask else []

private def canonArcCfg (label : Option CanonArcLabel) (word flags live count mask : List CanonArcSymbol) :
    steinerUnaryCanonicalArcMachine.Cfg := ⟨label,canonArcInitial,canonArcTapes word flags live count mask⟩

private abbrev CanonArcRun (a b : steinerUnaryCanonicalArcMachine.Cfg) (time : ℕ) :=
  EvalsToInTime steinerUnaryCanonicalArcMachine.step a (some b) time

private def canonArcOne {a b : steinerUnaryCanonicalArcMachine.Cfg}
    (move : steinerUnaryCanonicalArcMachine.step a = some b) : CanonArcRun a b 1 := ⟨⟨1,move⟩,le_rfl⟩

private def canonArcThen {a b c : steinerUnaryCanonicalArcMachine.Cfg} {x y : ℕ}
    (first : CanonArcRun a b x) (second : CanonArcRun b c y) : CanonArcRun a c (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ first second

private theorem canonArcUpdate0 (word flags live count mask new : List CanonArcSymbol) :
    Function.update (canonArcTapes word flags live count mask) 0 new =
      canonArcTapes new flags live count mask := by
  funext i
  by_cases same : i = 0
  · subst i; simp [canonArcTapes]
  · simp [canonArcTapes,same]

private theorem canonArcUpdate4 (word flags live count mask new : List CanonArcSymbol) :
    Function.update (canonArcTapes word flags live count mask) 4 new =
      canonArcTapes word new live count mask := by
  funext i
  by_cases same : i = 4
  · subst i; simp [canonArcTapes]
  · simp [canonArcTapes,same]

private theorem canonArcUpdate5 (word flags live count mask new : List CanonArcSymbol) :
    Function.update (canonArcTapes word flags live count mask) 5 new =
      canonArcTapes word flags new count mask := by
  funext i
  by_cases same : i = 5
  · subst i; simp [canonArcTapes]
  · simp [canonArcTapes,same]

private theorem canonArcUpdate8 (word flags live count mask new : List CanonArcSymbol) :
    Function.update (canonArcTapes word flags live count mask) 8 new =
      canonArcTapes word flags live new mask := by
  funext i
  by_cases same : i = 8
  · subst i; simp [canonArcTapes]
  · simp [canonArcTapes,same]

private theorem canonArcUpdate9 (word flags live count mask new : List CanonArcSymbol) :
    Function.update (canonArcTapes word flags live count mask) 9 new =
      canonArcTapes word flags live count new := by
  funext i
  by_cases same : i = 9
  · subst i; simp [canonArcTapes]
  · simp [canonArcTapes,same]

private theorem canonArcReadTally (word live count : List CanonArcSymbol) :
    steinerUnaryCanonicalArcMachine.step (canonArcCfg (some .readCount) word [] (canonArcTally::live) count []) =
      some (canonArcCfg (some .readCount) (canonArcTally::word) [] live (canonArcTally::count) []) := by
  simp only [FinTM2.step,steinerUnaryCanonicalArcMachine,canonArcCfg,TM2.step,TM2.stepAux,canonArcProgram,
    canonArcPop,canonArcKeep,canonArcNext,canonArcUpdate5,canonArcUpdate0,canonArcUpdate8]
  rfl

private theorem canonArcReadCountEnd (word live count : List CanonArcSymbol) :
    steinerUnaryCanonicalArcMachine.step (canonArcCfg (some .readCount) word [] (canonArcCountEnd::live) count []) =
      some (canonArcCfg (some .reloadCount) word [] (canonArcCountEnd::live) count []) := by
  simp only [FinTM2.step,steinerUnaryCanonicalArcMachine,canonArcCfg,TM2.step,TM2.stepAux,canonArcProgram,
    canonArcPop,canonArcKeep,canonArcNext,canonArcUpdate5]
  rfl

private theorem canonArcReplicate {s : CanonArcSymbol} (n : ℕ) (tail : List CanonArcSymbol) :
    List.replicate n s++s::tail = List.replicate (n+1) s++tail := by
  rw [List.replicate_succ',List.append_assoc,List.singleton_append]

private def canonArcReadCount (n : ℕ) (word live count : List CanonArcSymbol) :
    CanonArcRun
      (canonArcCfg (some .readCount) word [] (List.replicate n canonArcTally++canonArcCountEnd::live) count [])
      (canonArcCfg (some .reloadCount) (List.replicate n canonArcTally++word) [] (canonArcCountEnd::live)
        (List.replicate n canonArcTally++count) []) (n+1) := by
  induction n generalizing word count with
  | zero => exact canonArcOne (canonArcReadCountEnd word live count)
  | succ n ih =>
    have first := canonArcOne (canonArcReadTally word (List.replicate n canonArcTally++canonArcCountEnd::live) count)
    have all := canonArcThen first (ih (canonArcTally::word) (canonArcTally::count))
    rw [canonArcReplicate,canonArcReplicate] at all
    simpa only [List.replicate_succ,List.cons_append,Nat.add_comm] using all

private def canonArcMove
    (entry : List CanonArcSymbol → List CanonArcSymbol → steinerUnaryCanonicalArcMachine.Cfg)
    (exit : List CanonArcSymbol → steinerUnaryCanonicalArcMachine.Cfg)
    (step : ∀ symbol src dst, steinerUnaryCanonicalArcMachine.step (entry (symbol::src) dst) = some (entry src (symbol::dst)))
    (last : ∀ dst, steinerUnaryCanonicalArcMachine.step (entry [] dst) = some (exit dst))
    (src dst : List CanonArcSymbol) :
    CanonArcRun (entry src dst) (exit (src.reverse++dst)) (src.length+1) := by
  induction src generalizing dst with
  | nil => exact canonArcOne (last dst)
  | cons symbol src ih =>
    simpa only [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,Nat.add_comm] using
      canonArcThen (canonArcOne (step symbol src dst)) (ih (symbol::dst))

private def canonArcReloadCount (word live count : List CanonArcSymbol) :
    CanonArcRun (canonArcCfg (some .reloadCount) word [] live count [])
      (canonArcCfg (some canonArcFlagsStart) [] [] (word.reverse++live) count []) (word.length+1) := by
  refine canonArcMove (fun src dst => canonArcCfg (some .reloadCount) src [] dst count [])
    (fun dst => canonArcCfg (some canonArcFlagsStart) [] [] dst count []) ?_ ?_ word live
  · intro symbol src dst
    simp only [FinTM2.step,steinerUnaryCanonicalArcMachine,canonArcCfg,TM2.step,TM2.stepAux,canonArcProgram,
      canonArcCopy,canonArcPop,canonArcKeep,canonArcNext,canonArcUpdate0,canonArcUpdate5]
    rfl
  · intro dst
    simp only [FinTM2.step,steinerUnaryCanonicalArcMachine,canonArcCfg,TM2.step,TM2.stepAux,canonArcProgram,
      canonArcCopy,canonArcPop,canonArcKeep,canonArcNext,canonArcUpdate0]
    rfl

private def canonArcEnumerationInput (count word mask : List CanonArcSymbol) :
    CanonArcRun (canonArcCfg (some .enumerationInput) word [] [] count mask)
      (canonArcCfg (some canonArcEnumStart) (count.reverse++word) [] [] [] mask) (count.length+1) := by
  refine canonArcMove (fun src dst => canonArcCfg (some .enumerationInput) dst [] [] src mask)
    (fun dst => canonArcCfg (some canonArcEnumStart) dst [] [] [] mask) ?_ ?_ count word
  · intro symbol src dst
    simp only [FinTM2.step,steinerUnaryCanonicalArcMachine,canonArcCfg,TM2.step,TM2.stepAux,canonArcProgram,
      canonArcCopy,canonArcPop,canonArcKeep,canonArcNext,canonArcUpdate8,canonArcUpdate0]
    rfl
  · intro dst
    simp only [FinTM2.step,steinerUnaryCanonicalArcMachine,canonArcCfg,TM2.step,TM2.stepAux,canonArcProgram,
      canonArcCopy,canonArcPop,canonArcKeep,canonArcNext,canonArcUpdate8]
    rfl

private def canonArcTransferFlags (mask word : List CanonArcSymbol) :
    CanonArcRun (canonArcCfg (some .transferFlags) word [] [] [] mask)
      (canonArcCfg (some canonArcMaskStart) (mask.reverse++word) [] [] [] []) (mask.length+1) := by
  refine canonArcMove (fun src dst => canonArcCfg (some .transferFlags) dst [] [] [] src)
    (fun dst => canonArcCfg (some canonArcMaskStart) dst [] [] [] []) ?_ ?_ mask word
  · intro symbol src dst
    simp only [FinTM2.step,steinerUnaryCanonicalArcMachine,canonArcCfg,TM2.step,TM2.stepAux,canonArcProgram,
      canonArcCopy,canonArcPop,canonArcKeep,canonArcNext,canonArcUpdate9,canonArcUpdate0]
    rfl
  · intro dst
    simp only [FinTM2.step,steinerUnaryCanonicalArcMachine,canonArcCfg,TM2.step,TM2.stepAux,canonArcProgram,
      canonArcCopy,canonArcPop,canonArcKeep,canonArcNext,canonArcUpdate9]
    rfl

private def canonArcAddDivider (word mask : List CanonArcSymbol) :
    CanonArcRun (canonArcCfg (some .divider) word [] [] [] mask)
      (canonArcCfg (some .transferFlags) (canonArcMaskEnd::word) [] [] [] mask) 1 := by
  apply canonArcOne
  simp only [FinTM2.step,steinerUnaryCanonicalArcMachine,canonArcCfg,TM2.step,TM2.stepAux,canonArcProgram,
    canonArcNext,canonArcUpdate0]
  rfl

private def canonArcRawFlag (b : Bool) : CanonArcSymbol := Sum.inr (some b)

private theorem canonArcArchiveFlagStep (bit : Bool) (flags count mask : List CanonArcSymbol) :
    steinerUnaryCanonicalArcMachine.step (canonArcCfg (some .archiveFlags) [] (canonArcRawFlag bit::flags) [] count mask) =
      some (canonArcCfg (some .archiveFlags) [] flags [] count (Sum.inl bit::mask)) := by
  simp only [FinTM2.step,steinerUnaryCanonicalArcMachine,canonArcCfg,TM2.step,TM2.stepAux,canonArcProgram,
    canonArcPop,canonArcNext,canonArcUpdate4,canonArcUpdate9]
  rfl

private theorem canonArcArchiveFlagEnd (count mask : List CanonArcSymbol) :
    steinerUnaryCanonicalArcMachine.step (canonArcCfg (some .archiveFlags) [] [] [] count mask) =
      some (canonArcCfg (some .enumerationInput) [] [] [] count mask) := by
  simp only [FinTM2.step,steinerUnaryCanonicalArcMachine,canonArcCfg,TM2.step,TM2.stepAux,canonArcProgram,
    canonArcPop,canonArcNext,canonArcUpdate4]
  rfl

private def canonArcArchiveFlags (bits : List Bool) (count mask : List CanonArcSymbol) :
    CanonArcRun (canonArcCfg (some .archiveFlags) [] (bits.map canonArcRawFlag) [] count mask)
      (canonArcCfg (some .enumerationInput) [] [] [] count ((bits.map Sum.inl).reverse++mask)) (bits.length+1) := by
  induction bits generalizing mask with
  | nil => exact canonArcOne (canonArcArchiveFlagEnd count mask)
  | cons bit bits ih =>
    have first := canonArcOne (canonArcArchiveFlagStep bit (bits.map canonArcRawFlag) count mask)
    simpa only [List.map_cons,List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,Nat.add_comm] using
      canonArcThen first (ih (Sum.inl bit::mask))

private theorem canonArcMountedTapes {k : ℕ} (fits : k ≤ 8) (first : Fin k)
    (word count mask : List CanonArcSymbol) (active : Fin k → List CanonArcSymbol)
    (shape : ∀ i, active i = if i = first then word else []) :
    let slots := canonArcSlots k fits
    let passive := canonArcTapes [] [] [] count mask
    StackIndexEmbedding.tapesAt slots active passive = Function.update passive (slots first) word := by
  dsimp only
  let slots := canonArcSlots k fits
  let passive := canonArcTapes [] [] [] count mask
  change StackIndexEmbedding.tapesAt slots active passive = Function.update passive (slots first) word
  funext j
  by_cases mounted : ∃ i, slots i = j
  · obtain ⟨i,rfl⟩ := mounted
    rw [StackIndexEmbedding.tapesAt_image,shape]
    by_cases same : i = first
    · subst i
      simp
    · have before8 : slots i ≠ 8 := by
        intro sameSlot
        have number : i.val = 8 := congrArg Fin.val sameSlot
        omega
      have before9 : slots i ≠ 9 := by
        intro sameSlot
        have number : i.val = 9 := congrArg Fin.val sameSlot
        omega
      rw [ite_eq_right same,Function.update_of_ne (slots.injective.ne same)]
      simp [passive,canonArcTapes,before8,before9]
  · have outside : ∀ i, slots i ≠ j := fun i eq => mounted ⟨i,eq⟩
    rw [StackIndexEmbedding.tapesAt_extra _ _ _ outside,Function.update_of_ne ((outside first).symm)]

private noncomputable def canonArcLift {C : Type} {base : C → Option C}
    (mount : C → steinerUnaryCanonicalArcMachine.Cfg)
    (simulate : ∀ {a b : C}, base a = some b → steinerUnaryCanonicalArcMachine.step (mount a) = some (mount b))
    {a b : C} {entry exit : steinerUnaryCanonicalArcMachine.Cfg} {time : ℕ}
    (initial : mount a = entry) (terminal : mount b = exit)
    (run : EvalsToInTime base a (some b) time) : CanonArcRun entry exit time := by
  have trace := iterate_map_some (base := base) mount (fun move => simulate move) run.steps run.evals_in_steps
  rw [initial,terminal] at trace
  exact ⟨⟨run.steps,trace⟩,run.steps_le_m⟩

private noncomputable def canonArcFlagsMounted (count : List CanonArcSymbol) (c : CanonArcFlags.Cfg) :
    steinerUnaryCanonicalArcMachine.Cfg :=
  StackIndexEmbedding.configuration canonArcFlagsSlots (canonArcTapes [] [] [] count []) (canonArcFlagsTag.returningConfiguration .archiveFlags c)

private theorem canonArcFlagsStep (count : List CanonArcSymbol) {a b : CanonArcFlags.Cfg}
    (move : CanonArcFlags.step a = some b) :
    steinerUnaryCanonicalArcMachine.step (canonArcFlagsMounted count a) = some (canonArcFlagsMounted count b) := by
  have tagged := canonArcFlagsTag.step_embedded_return .archiveFlags (base := CanonArcFlags.m)
    (host := canonArcFlagsCode) (fun _ => rfl) move
  have embedded := StackIndexEmbedding.step_on canonArcFlagsSlots (base := canonArcFlagsCode)
    (canonArcTapes [] [] [] count []) (canonArcFlagsTag.returningConfiguration .archiveFlags a)
  rw [tagged] at embedded
  rcases a with ⟨label,r,tapes⟩
  cases label with
  | none => contradiction
  | some _ => exact embedded

private theorem canonArcFlagsInit (count : List CanonArcSymbol) (word : List (Option Bool)) :
    canonArcFlagsMounted count (initList CanonArcFlags word) =
      canonArcCfg (some canonArcFlagsStart) [] [] (word.map Sum.inr) count [] := by
  apply congrArg (fun stk : Fin 10 → List CanonArcSymbol =>
    (⟨(some canonArcFlagsStart),canonArcInitial,stk⟩ : steinerUnaryCanonicalArcMachine.Cfg))
  refine (canonArcMountedTapes (by decide : 8 ≤ 8) 5 (word.map Sum.inr) count [] _ ?_).trans
    (canonArcUpdate5 [] [] [] count [] (word.map Sum.inr))
  intro i
  change ((initList CanonArcFlags word).stk i).map Sum.inr = _
  simp [initList,CanonArcFlags,steinerUnaryGraphArcFlagsMachine]
  split <;> rfl

private theorem canonArcFlagsHalt (count : List CanonArcSymbol) (word : List (Option Bool)) :
    canonArcFlagsMounted count (haltList CanonArcFlags word) =
      canonArcCfg (some .archiveFlags) [] (word.map Sum.inr) [] count [] := by
  apply congrArg (fun stk : Fin 10 → List CanonArcSymbol =>
    (⟨(some .archiveFlags),canonArcInitial,stk⟩ : steinerUnaryCanonicalArcMachine.Cfg))
  refine (canonArcMountedTapes (by decide : 8 ≤ 8) 4 (word.map Sum.inr) count [] _ ?_).trans
    (canonArcUpdate4 [] [] [] count [] (word.map Sum.inr))
  intro i
  change ((haltList CanonArcFlags word).stk i).map Sum.inr = _
  simp [haltList,CanonArcFlags,steinerUnaryGraphArcFlagsMachine]
  split <;> rfl

private noncomputable def canonArcEnumMounted (mask : List CanonArcSymbol) (c : CanonArcEnum.Cfg) :
    steinerUnaryCanonicalArcMachine.Cfg :=
  StackIndexEmbedding.configuration canonArcEnumSlots (canonArcTapes [] [] [] [] mask) (canonArcEnumTag.returningConfiguration .divider c)

private theorem canonArcEnumStep (mask : List CanonArcSymbol) {a b : CanonArcEnum.Cfg}
    (move : CanonArcEnum.step a = some b) :
    steinerUnaryCanonicalArcMachine.step (canonArcEnumMounted mask a) = some (canonArcEnumMounted mask b) := by
  have tagged := canonArcEnumTag.step_embedded_return .divider (base := CanonArcEnum.m)
    (host := canonArcEnumCode) (fun _ => rfl) move
  have embedded := StackIndexEmbedding.step_on canonArcEnumSlots (base := canonArcEnumCode)
    (canonArcTapes [] [] [] [] mask) (canonArcEnumTag.returningConfiguration .divider a)
  rw [tagged] at embedded
  rcases a with ⟨label,r,tapes⟩
  cases label with
  | none => contradiction
  | some _ => exact embedded

private theorem canonArcEnumInit (mask : List CanonArcSymbol) (word : List (Option Bool)) :
    canonArcEnumMounted mask (initList CanonArcEnum word) =
      canonArcCfg (some canonArcEnumStart) (word.map Sum.inr) [] [] [] mask := by
  apply congrArg (fun stk : Fin 10 → List CanonArcSymbol =>
    (⟨(some canonArcEnumStart),canonArcInitial,stk⟩ : steinerUnaryCanonicalArcMachine.Cfg))
  refine (canonArcMountedTapes (by decide : 5 ≤ 8) 0 (word.map Sum.inr) [] mask _ ?_).trans
    (canonArcUpdate0 [] [] [] [] mask (word.map Sum.inr))
  intro i
  change ((initList CanonArcEnum word).stk i).map Sum.inr = _
  simp [initList,CanonArcEnum,steinerUnaryArcEnumerationMachine]
  split <;> rfl

private theorem canonArcEnumHalt (mask : List CanonArcSymbol) (word : List (Option Bool)) :
    canonArcEnumMounted mask (haltList CanonArcEnum word) =
      canonArcCfg (some .divider) (word.map Sum.inr) [] [] [] mask := by
  apply congrArg (fun stk : Fin 10 → List CanonArcSymbol =>
    (⟨(some .divider),canonArcInitial,stk⟩ : steinerUnaryCanonicalArcMachine.Cfg))
  refine (canonArcMountedTapes (by decide : 5 ≤ 8) 0 (word.map Sum.inr) [] mask _ ?_).trans
    (canonArcUpdate0 [] [] [] [] mask (word.map Sum.inr))
  intro i
  change ((haltList CanonArcEnum word).stk i).map Sum.inr = _
  simp [haltList,CanonArcEnum,steinerUnaryArcEnumerationMachine]
  split <;> rfl

private noncomputable def canonArcMaskMounted (c : CanonArcMask.Cfg) :
    steinerUnaryCanonicalArcMachine.Cfg :=
  StackIndexEmbedding.configuration canonArcMaskSlots (canonArcTapes [] [] [] [] []) (canonArcMaskTag.configuration c)

private theorem canonArcMaskStep {a b : CanonArcMask.Cfg}
    (move : CanonArcMask.step a = some b) :
    steinerUnaryCanonicalArcMachine.step (canonArcMaskMounted a) = some (canonArcMaskMounted b) := by
  have tagged := canonArcMaskTag.step_embedded (base := CanonArcMask.m) (host := canonArcMaskCode) (fun _ => rfl) a
  rw [show TM2.step CanonArcMask.m a = some b from move] at tagged
  change _ = some (canonArcMaskTag.configuration b) at tagged
  have embedded := StackIndexEmbedding.step_on canonArcMaskSlots (base := canonArcMaskCode)
    (canonArcTapes [] [] [] [] []) (canonArcMaskTag.configuration a)
  rw [tagged] at embedded
  rcases a with ⟨label,r,tapes⟩
  cases label with
  | none => contradiction
  | some _ => exact embedded

private theorem canonArcMaskInit (word : List (CanonArcSymbol)) :
    canonArcMaskMounted (initList CanonArcMask word) =
      canonArcCfg (some canonArcMaskStart) word [] [] [] [] := by
  apply congrArg (fun stk : Fin 10 → List CanonArcSymbol =>
    (⟨(some canonArcMaskStart),canonArcInitial,stk⟩ : steinerUnaryCanonicalArcMachine.Cfg))
  refine (canonArcMountedTapes (by decide : 4 ≤ 8) 0 word [] [] _ ?_).trans
    (canonArcUpdate0 [] [] [] [] [] word)
  intro i
  change ((initList CanonArcMask word).stk i).map id = _
  rw [List.map_id]
  rfl

private theorem canonArcMaskHalt (word : List (CanonArcSymbol)) :
    canonArcMaskMounted (haltList CanonArcMask word) =
      canonArcCfg none word [] [] [] [] := by
  apply congrArg (fun stk : Fin 10 → List CanonArcSymbol =>
    (⟨none,canonArcInitial,stk⟩ : steinerUnaryCanonicalArcMachine.Cfg))
  refine (canonArcMountedTapes (by decide : 4 ≤ 8) 0 word [] [] _ ?_).trans
    (canonArcUpdate0 [] [] [] [] [] word)
  intro i
  change ((haltList CanonArcMask word).stk i).map id = _
  rw [List.map_id]
  rfl

private theorem canonArcInit (word : List CanonArcSymbol) :
    initList steinerUnaryCanonicalArcMachine word = canonArcCfg (some .readCount) [] [] word [] [] := by
  apply congrArg (fun stk : Fin 10 → List CanonArcSymbol =>
    (⟨some .readCount,canonArcInitial,stk⟩ : steinerUnaryCanonicalArcMachine.Cfg))
  funext i
  by_cases same : i = 5
  · subst i; rfl
  · simp [steinerUnaryCanonicalArcMachine,canonArcTapes,same]

private theorem canonArcHalt (word : List CanonArcSymbol) :
    haltList steinerUnaryCanonicalArcMachine word = canonArcCfg none word [] [] [] [] := by
  apply congrArg (fun stk : Fin 10 → List CanonArcSymbol =>
    (⟨none,canonArcInitial,stk⟩ : steinerUnaryCanonicalArcMachine.Cfg))
  funext i
  by_cases same : i = 0
  · subst i; rfl
  · simp [steinerUnaryCanonicalArcMachine,canonArcTapes,same]

private theorem canonArcInput {n : ℕ} (rows : List (Fin n × Fin n)) :
    encodeSteinerUnaryGraphHopCodes rows = List.replicate n canonArcTally++canonArcCountEnd::
      (encodeSteinerUnaryArcRows (rows.map steinerUnaryArcValues)).map Sum.inr := by
  simp only [encodeSteinerUnaryGraphHopCodes,encodeSteinerUnaryGraphQueryFrame,encodeSteinerUnaryArcEnumerationInput,
    List.map_append,List.map_replicate,List.map_cons,canonArcTally,canonArcCountEnd]

private noncomputable def canonArcFlagsTime (X : ℕ) : ℕ := steinerUnaryGraphArcFlagsMachine_polytime.time.eval X

private theorem canonArcFlagsTime_eval (X : ℕ) :
    canonArcFlagsTime X = 5*(X^3+X^2+X)^2+14*(X^3+X^2+X)+2*X^3+5*X^2+9*X+11 := by
  simp only [canonArcFlagsTime,steinerUnaryGraphArcFlagsMachine_polytime,Polynomial.eval_add,Polynomial.eval_mul,
    Polynomial.eval_pow,Polynomial.eval_C,Polynomial.eval_X]

/-- The native bound includes computing the membership table, enumerating
pairs, selecting the present rows, and each stack transfer. -/
noncomputable def steinerUnaryCanonicalArcTime (X : ℕ) : ℕ :=
  canonArcFlagsTime X+5*X^3+13*X^2+9*X+13

/-- The original graph counts and rows are enough to produce its
canonical sorted distinct arc list in the stated transition budget. -/
noncomputable def steinerUnaryCanonicalArcMachine_run {n : ℕ} (rows : List (Fin n × Fin n)) :
    let input := encodeSteinerUnaryGraphHopCodes rows
    TM2OutputsInTime steinerUnaryCanonicalArcMachine input
      (some (steinerUnaryCanonicalArcAnswer rows)) (steinerUnaryCanonicalArcTime input.length) := by
  let input := encodeSteinerUnaryGraphHopCodes rows
  let X := input.length
  let count := List.replicate n canonArcTally
  let graphRows := (encodeSteinerUnaryArcRows (rows.map steinerUnaryArcValues)).map (Sum.inr : Option Bool → CanonArcSymbol)
  let rawGraph := encodeSteinerUnaryGraphQueryFrame (n,rows.map steinerUnaryArcValues)
  let bits := (steinerAllArcQueries n).map fun edge => decide (edge ∈ rows.toFinset)
  let rawFlags := bits.map some
  let mask := bits.map (Sum.inl : Bool → CanonArcSymbol)
  let enumeration := steinerUnaryArcEnumerationAnswer n
  let frame := encodeSteinerUnaryArcMask (steinerUnaryArcMaskForGraph rows.toFinset)
  have read := canonArcReadCount n [] graphRows []
  rw [List.append_nil] at read
  have reload := canonArcReloadCount count (canonArcCountEnd::graphRows) count
  have countLen : count.length = n := List.length_replicate
  have countRev : count.reverse = count := List.reverse_replicate
  rw [countRev,countLen,← canonArcInput rows] at reload
  have first := canonArcThen read reload
  have rawFlagsLength : rawGraph.length = X := by simp [rawGraph,X,input,encodeSteinerUnaryGraphHopCodes]
  have flagTime := steinerUnaryGraphArcFlagsMachine_finset rows
  have flagChild : EvalsToInTime CanonArcFlags.step (initList CanonArcFlags rawGraph)
      (some (haltList CanonArcFlags rawFlags)) (canonArcFlagsTime X) := by
    change TM2OutputsInTime CanonArcFlags rawGraph (some rawFlags) (canonArcFlagsTime X)
    rw [canonArcFlagsTime_eval,← rawFlagsLength]
    simpa only [rawFlags,bits,List.map_map,Function.comp_def] using flagTime
  have flags := canonArcLift (base := CanonArcFlags.step) (canonArcFlagsMounted count)
    (fun move => canonArcFlagsStep count move) (canonArcFlagsInit count rawGraph) (canonArcFlagsHalt count rawFlags) flagChild
  have flagged : rawFlags.map (Sum.inr : Option Bool → CanonArcSymbol) = bits.map canonArcRawFlag := by
    simp only [rawFlags,List.map_map,Function.comp_def]
    rfl
  rw [flagged] at flags
  have archive := canonArcArchiveFlags bits count []
  rw [List.append_nil] at archive
  have feed := canonArcEnumerationInput count [] mask.reverse
  rw [countRev,List.append_nil,countLen] at feed
  have childEnum : EvalsToInTime CanonArcEnum.step (initList CanonArcEnum (encodeSteinerUnaryArcEnumerationInput n))
      (some (haltList CanonArcEnum enumeration)) (2*n^3+5*n^2+6*n+3) :=
    steinerUnaryArcEnumerationMachine_run n
  have enum := canonArcLift (base := CanonArcEnum.step) (canonArcEnumMounted mask.reverse)
    (fun move => canonArcEnumStep mask.reverse move) (canonArcEnumInit mask.reverse (encodeSteinerUnaryArcEnumerationInput n))
    (canonArcEnumHalt mask.reverse enumeration) childEnum
  have enumCount : (encodeSteinerUnaryArcEnumerationInput n).map (Sum.inr : Option Bool → CanonArcSymbol) = count := by
    simp only [encodeSteinerUnaryArcEnumerationInput,List.map_replicate,count,canonArcTally]
  rw [enumCount] at enum
  have d := canonArcAddDivider (enumeration.map Sum.inr) mask.reverse
  have transfer := canonArcTransferFlags mask.reverse (canonArcMaskEnd::enumeration.map Sum.inr)
  rw [List.reverse_reverse,List.length_reverse] at transfer
  have useFrame : mask++canonArcMaskEnd::enumeration.map Sum.inr = frame := by
    change _ = encodeSteinerUnaryArcMask (steinerUnaryArcMaskForGraph rows.toFinset)
    rw [encodeSteinerUnaryArcMask_graphFrame]
    simp only [mask,bits,canonArcMaskEnd,enumeration,List.map_map,Function.comp_def]
  rw [useFrame] at transfer
  have prior := canonArcThen (canonArcThen (canonArcThen first flags) archive) feed
  have load := canonArcThen (canonArcThen enum d) transfer
  have maskTime : frame.length = n^3+2*n^2+1 := encodeSteinerUnaryArcMask_graphLength rows.toFinset
  have childMask : EvalsToInTime CanonArcMask.step (initList CanonArcMask frame)
      (some (haltList CanonArcMask (steinerUnaryCanonicalArcAnswer rows))) (3*frame.length+1) :=
    steinerUnaryArcMaskMachine_canonical rows.toFinset
  have selected := canonArcLift (base := CanonArcMask.step) canonArcMaskMounted
    (fun move => canonArcMaskStep move) (canonArcMaskInit frame)
    (canonArcMaskHalt (steinerUnaryCanonicalArcAnswer rows)) childMask
  have all := canonArcThen (canonArcThen prior load) selected
  change EvalsToInTime steinerUnaryCanonicalArcMachine.step
    (initList steinerUnaryCanonicalArcMachine (encodeSteinerUnaryGraphHopCodes rows))
    (some (haltList steinerUnaryCanonicalArcMachine (steinerUnaryCanonicalArcAnswer rows))) (steinerUnaryCanonicalArcTime X)
  rw [canonArcInit,canonArcHalt,canonArcInput]
  refine ⟨all.toEvalsTo,all.steps_le_m.trans ?_⟩
  have fLen : bits.length = n^2 := by simp [bits,steinerAllArcQueries_length,pow_two]
  have maskLen : mask.length = n^2 := by simp [mask,fLen]
  have inputLen : X = n+graphRows.length+1 := by
    change (encodeSteinerUnaryGraphHopCodes rows).length = _
    rw [canonArcInput]
    simp only [List.length_append,List.length_replicate,List.length_cons,graphRows]
    omega
  have enough : n ≤ X := by omega
  have square := Nat.pow_le_pow_left enough 2
  have cube := Nat.pow_le_pow_left enough 3
  simp only [fLen,maskLen,maskTime,steinerUnaryCanonicalArcTime]
  change n+1+(n+1)+canonArcFlagsTime X+(n^2+1)+(n+1)+
    (2*n^3+5*n^2+6*n+3+1+(n^2+1))+(3*(n^3+2*n^2+1)+1) ≤ _
  omega

/-- The transition polynomial is in the complete original unary graph frame. -/
noncomputable def steinerUnaryCanonicalArcPolynomial : Polynomial ℕ :=
  let X : Polynomial ℕ := Polynomial.X
  steinerUnaryGraphArcFlagsMachine_polytime.time+
    Polynomial.C 5*X^3+Polynomial.C 13*X^2+Polynomial.C 9*X+Polynomial.C 13

theorem steinerUnaryCanonicalArcPolynomial_eval (X : ℕ) :
    steinerUnaryCanonicalArcPolynomial.eval X = steinerUnaryCanonicalArcTime X := by
  simp only [steinerUnaryCanonicalArcPolynomial,steinerUnaryCanonicalArcTime,canonArcFlagsTime,
    Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X,Polynomial.eval_pow]

/-- Computing the canonical arcs from arbitrary original unary rows on Fin n is native polynomial time. -/
noncomputable def steinerUnaryCanonicalArcMachine_polytime :
    TM2ComputableInPolyTime
      (fun input : Σ n : ℕ, List (Fin n × Fin n) => encodeSteinerUnaryGraphHopCodes input.2)
      id (fun input => steinerUnaryCanonicalArcAnswer input.2) where
  tm := steinerUnaryCanonicalArcMachine
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time := steinerUnaryCanonicalArcPolynomial
  outputsFun input := by
    simpa only [Equiv.refl,List.map_id_fun,id_eq,steinerUnaryCanonicalArcPolynomial_eval] using
      steinerUnaryCanonicalArcMachine_run input.2

/-- Position i in the output frames exactly the arc selected by the source decoder's inverse rank. -/
theorem steinerUnaryCanonicalArcAnswer_source {n : ℕ} (rows : List (Fin n × Fin n)) :
    steinerUnaryCanonicalArcAnswer rows =
      (encodeSteinerUnaryArcRows (List.ofFn fun i : Fin rows.toFinset.card =>
        steinerUnaryArcValues (((steinerArcIndex rows.toFinset).symm i).val))).map Sum.inr := by
  let G := rows.toFinset
  have exactRows : steinerPresentArcQueries G = List.ofFn fun i : Fin G.card => ((steinerArcIndex G).symm i).val := by
    apply List.ext_getElem
    · rw [steinerPresentArcQueries_length,List.length_ofFn]
    · intro i left right
      rw [List.getElem_ofFn]
      exact steinerPresentArcQueries_get G ⟨i,by simpa only [List.length_ofFn] using right⟩
  change (encodeSteinerUnaryArcRows ((steinerPresentArcQueries G).map steinerUnaryArcValues)).map Sum.inr =
    (encodeSteinerUnaryArcRows (List.ofFn fun i : Fin G.card =>
      steinerUnaryArcValues (((steinerArcIndex G).symm i).val))).map Sum.inr
  simp only [exactRows,List.map_ofFn,Function.comp_def]

/-- Every canonical row has two bounded endpoint fields, and the table
contains at most one row for each ordered vertex pair. -/
theorem steinerUnaryCanonicalArcAnswer_length_le {n : ℕ} (rows : List (Fin n × Fin n)) :
    (steinerUnaryCanonicalArcAnswer rows).length ≤ 2*n^3 := by
  have fields : ∀ pairs : List (Fin n × Fin n),
      (encodeSteinerUnaryArcRows (pairs.map steinerUnaryArcValues)).length ≤ (2*n)*pairs.length := by
    intro pairs
    induction pairs with
    | nil => exact Nat.le_refl 0
    | cons pair pairs ih =>
      obtain ⟨u,v⟩ := pair
      change (encodeSteinerUnaryArcRows ((u.val,v.val)::pairs.map steinerUnaryArcValues)).length ≤ 2*n*(pairs.length+1)
      rw [encodeSteinerUnaryArcRows_cons]
      simp only [List.length_append,List.length_replicate,List.length_cons,Nat.mul_succ]
      have uBound := u.isLt
      have vBound := v.isLt
      omega
  let G := rows.toFinset
  have count : G.card ≤ n*n := by
    simpa using (Finset.card_le_univ G)
  rw [steinerUnaryCanonicalArcAnswer,List.length_map]
  calc
    _ ≤ (2*n)*(steinerPresentArcQueries G).length := fields _
    _ ≤ (2*n)*(n*n) := by
      rw [steinerPresentArcQueries_length]
      exact Nat.mul_le_mul_left _ count
    _ = _ := by ring

end OnlineReachabilityPreservers
