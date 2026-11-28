import OnlineReachabilityPreservers.SteinerSeedWordValues

/-! Extract the high-first early field and replace it with exact unary
values. Keep the rest of the native seed packet on the live stack. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev SeedEarlySymbol := SteinerGraphSeedStartSymbol
private abbrev SeedEarlyBatch := steinerEndpointUnaryBatchMachine
private instance : Fintype SeedEarlyBatch.Λ := SeedEarlyBatch.ΛFin
private instance : Fintype SeedEarlyBatch.σ := SeedEarlyBatch.σFin

private inductive SeedEarlyLabel where
  | read | record | feed | convert (label : SeedEarlyBatch.Λ) | collect | finish
  deriving Fintype

private abbrev SeedEarlyRegister := Option SeedEarlySymbol × SeedEarlyBatch.σ
private abbrev SeedEarlyCode := StackMachineTag.Program (Fin 9) SeedEarlySymbol SeedEarlyLabel SeedEarlyRegister

private def seedEarlyInitial : SeedEarlyRegister := (none,SeedEarlyBatch.initialState)
private def seedEarlyBit (bit : Bool) : SeedEarlySymbol := steinerGraphSeedWordSymbol (some bit)
private def seedEarlyRowEnd : SeedEarlySymbol := steinerGraphSeedWordSymbol none
private def seedEarlyFieldEnd : SeedEarlySymbol := steinerGraphSeedEarlyDivider
private def seedEarlyPacketEnd : SeedEarlySymbol := Sum.inl ()

private def seedEarlyNext (label : SeedEarlyLabel) : SeedEarlyCode :=
  load (fun _ => seedEarlyInitial) (goto fun _ => label)
private def seedEarlyStop : SeedEarlyCode := load (fun _ => seedEarlyInitial) halt
private def seedEarlyPop (slot : Fin 9) (rest : SeedEarlyCode) : SeedEarlyCode :=
  pop slot (fun _ symbol => (symbol,SeedEarlyBatch.initialState)) rest
private def seedEarlyKeep (slot : Fin 9) (rest : SeedEarlyCode) : SeedEarlyCode :=
  push slot (fun r => r.1.getD seedEarlyRowEnd) rest
private def seedEarlyCopy (src dst : Fin 9) (again : SeedEarlyLabel) (finish : SeedEarlyCode) : SeedEarlyCode :=
  seedEarlyPop src <| branch (fun r => r.1.isSome) (seedEarlyKeep dst (seedEarlyNext again)) finish

private def seedEarlyDecode : SeedEarlySymbol → Option (Option Bool)
  | Sum.inr (Sum.inr (Sum.inr symbol)) => some symbol
  | _ => none

private def seedEarlyTag : StackMachineTag (Option Bool) SeedEarlySymbol SeedEarlyBatch.Λ SeedEarlyLabel
    SeedEarlyBatch.σ SeedEarlyRegister where
  writeSymbol := steinerGraphSeedWordSymbol
  readSymbol := seedEarlyDecode
  writeRegister s := (none,s)
  readRegister r := r.2
  writeLabel := .convert
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def seedEarlySlots : Fin 6 ↪ Fin 9 where
  toFun i := ⟨i.val+1,by omega⟩
  inj' := by
    intro a b same
    apply Fin.ext
    have numbers := congrArg (Fin.val : Fin 9 → ℕ) same
    change a.val+1 = b.val+1 at numbers
    omega

private def seedEarlyStart : SeedEarlyLabel := .convert SeedEarlyBatch.main

private def seedEarlyInner : SeedEarlyLabel → StackMachineTag.Program (Fin 6) SeedEarlySymbol SeedEarlyLabel SeedEarlyRegister
  | .convert label => seedEarlyTag.returningStatement .collect (SeedEarlyBatch.m label)
  | _ => halt

private def seedEarlyIsBit : Option SeedEarlySymbol → Bool
  | some (Sum.inr (Sum.inr (Sum.inr (some _)))) => true
  | _ => false

private def seedEarlyProgram : SeedEarlyLabel → SeedEarlyCode
  | .read => seedEarlyPop 0 <| branch (fun r => seedEarlyIsBit r.1)
      (seedEarlyKeep 7 (seedEarlyNext .read))
      (branch (fun r => r.1 == some seedEarlyRowEnd)
        (seedEarlyNext .record)
        (branch (fun r => r.1 == some seedEarlyFieldEnd)
          (seedEarlyNext .feed)
          (branch (fun r => r.1 == some seedEarlyPacketEnd) (seedEarlyKeep 0 seedEarlyStop) seedEarlyStop)))
  | .record => seedEarlyCopy 7 8 .record (push 8 (fun _ => seedEarlyRowEnd) (seedEarlyNext .read))
  | .feed => seedEarlyCopy 8 5 .feed (seedEarlyNext seedEarlyStart)
  | .convert label => StackIndexEmbedding.statement seedEarlySlots (seedEarlyInner (.convert label))
  | .collect => seedEarlyCopy 5 8 .collect (push 0 (fun _ => seedEarlyFieldEnd) (seedEarlyNext .finish))
  | .finish => seedEarlyCopy 8 0 .finish seedEarlyStop

/-- On a successful native seed packet, reverse each early word for the
existing converter, then put the exact unary values before the same
early boundary. The later fields stay on stack zero throughout. -/
abbrev steinerSeedEarlyValuesMachine : FinTM2 where
  K := Fin 9
  k₀ := 0
  k₁ := 0
  Γ _ := SeedEarlySymbol
  Λ := SeedEarlyLabel
  main := .read
  σ := SeedEarlyRegister
  initialState := seedEarlyInitial
  m := seedEarlyProgram

private def seedEarlyTapes (live child row archive : List SeedEarlySymbol) : Fin 9 → List SeedEarlySymbol :=
  ![live,[],[],[],[],child,[],row,archive]

private def seedEarlyCfg (label : Option SeedEarlyLabel) (live child row archive : List SeedEarlySymbol) :
    steinerSeedEarlyValuesMachine.Cfg := ⟨label,seedEarlyInitial,seedEarlyTapes live child row archive⟩

private abbrev SeedEarlyRun (a b : steinerSeedEarlyValuesMachine.Cfg) (time : ℕ) :=
  EvalsToInTime steinerSeedEarlyValuesMachine.step a (some b) time

private def seedEarlyOne {a b : steinerSeedEarlyValuesMachine.Cfg}
    (move : steinerSeedEarlyValuesMachine.step a = some b) : SeedEarlyRun a b 1 := ⟨⟨1,move⟩,le_rfl⟩

private def seedEarlyThen {a b c : steinerSeedEarlyValuesMachine.Cfg} {x y : ℕ}
    (first : SeedEarlyRun a b x) (second : SeedEarlyRun b c y) : SeedEarlyRun a c (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ first second

private def seedEarlyMove
    (entry : List SeedEarlySymbol → List SeedEarlySymbol → steinerSeedEarlyValuesMachine.Cfg)
    (exit : List SeedEarlySymbol → steinerSeedEarlyValuesMachine.Cfg)
    (step : ∀ symbol src dst, steinerSeedEarlyValuesMachine.step (entry (symbol::src) dst) = some (entry src (symbol::dst)))
    (last : ∀ dst, steinerSeedEarlyValuesMachine.step (entry [] dst) = some (exit dst))
    (src dst : List SeedEarlySymbol) :
    SeedEarlyRun (entry src dst) (exit (src.reverse++dst)) (src.length+1) := by
  induction src generalizing dst with
  | nil => exact seedEarlyOne (last dst)
  | cons symbol src ih =>
    simpa only [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,Nat.add_comm] using
      seedEarlyThen (seedEarlyOne (step symbol src dst)) (ih (symbol::dst))

private theorem seedEarlyUpdate0 (live child row archive new : List SeedEarlySymbol) :
    Function.update (seedEarlyTapes live child row archive) 0 new =
      seedEarlyTapes new child row archive := by
  funext i
  fin_cases i <;> rfl

private theorem seedEarlyUpdate5 (live child row archive new : List SeedEarlySymbol) :
    Function.update (seedEarlyTapes live child row archive) 5 new =
      seedEarlyTapes live new row archive := by
  funext i
  fin_cases i <;> rfl

private theorem seedEarlyUpdate7 (live child row archive new : List SeedEarlySymbol) :
    Function.update (seedEarlyTapes live child row archive) 7 new =
      seedEarlyTapes live child new archive := by
  funext i
  fin_cases i <;> rfl

private theorem seedEarlyUpdate8 (live child row archive new : List SeedEarlySymbol) :
    Function.update (seedEarlyTapes live child row archive) 8 new =
      seedEarlyTapes live child row new := by
  funext i
  fin_cases i <;> rfl

private theorem seedEarlyReadBit (bit : Bool) (live row archive : List SeedEarlySymbol) :
    steinerSeedEarlyValuesMachine.step (seedEarlyCfg (some .read) (seedEarlyBit bit::live) [] row archive) =
      some (seedEarlyCfg (some .read) live [] (seedEarlyBit bit::row) archive) := by
  simp only [FinTM2.step,steinerSeedEarlyValuesMachine,seedEarlyCfg,TM2.step,TM2.stepAux,seedEarlyProgram,
    seedEarlyPop,seedEarlyKeep,seedEarlyNext,seedEarlyUpdate0,seedEarlyUpdate7]
  rfl

private theorem seedEarlyReadRowEnd (live row archive : List SeedEarlySymbol) :
    steinerSeedEarlyValuesMachine.step (seedEarlyCfg (some .read) (seedEarlyRowEnd::live) [] row archive) =
      some (seedEarlyCfg (some .record) live [] row archive) := by
  simp only [FinTM2.step,steinerSeedEarlyValuesMachine,seedEarlyCfg,TM2.step,TM2.stepAux,seedEarlyProgram,
    seedEarlyPop,seedEarlyKeep,seedEarlyNext,seedEarlyUpdate0]
  rfl

private theorem seedEarlyReadFieldEnd (live archive : List SeedEarlySymbol) :
    steinerSeedEarlyValuesMachine.step (seedEarlyCfg (some .read) (seedEarlyFieldEnd::live) [] [] archive) =
      some (seedEarlyCfg (some .feed) live [] [] archive) := by
  simp only [FinTM2.step,steinerSeedEarlyValuesMachine,seedEarlyCfg,TM2.step,TM2.stepAux,seedEarlyProgram,
    seedEarlyPop,seedEarlyKeep,seedEarlyNext,seedEarlyUpdate0]
  rfl

private def seedEarlyReadWord (word : List Bool) (live row archive : List SeedEarlySymbol) :
    SeedEarlyRun (seedEarlyCfg (some .read) (word.map seedEarlyBit++seedEarlyRowEnd::live) [] row archive)
      (seedEarlyCfg (some .record) live [] ((word.map seedEarlyBit).reverse++row) archive) (word.length+1) := by
  induction word generalizing row with
  | nil => exact seedEarlyOne (seedEarlyReadRowEnd live row archive)
  | cons bit word ih =>
    have first := seedEarlyOne (seedEarlyReadBit bit (word.map seedEarlyBit++seedEarlyRowEnd::live) row archive)
    simpa only [List.map_cons,List.cons_append,List.reverse_cons,List.append_assoc,List.singleton_append,
      List.nil_append,List.length_cons,Nat.add_comm] using seedEarlyThen first (ih (seedEarlyBit bit::row))

private def seedEarlyRecord (word live archive : List SeedEarlySymbol) :
    SeedEarlyRun (seedEarlyCfg (some .record) live [] word archive)
      (seedEarlyCfg (some .read) live [] [] (seedEarlyRowEnd::(word.reverse++archive))) (word.length+1) := by
  refine seedEarlyMove (fun src dst => seedEarlyCfg (some .record) live [] src dst)
    (fun dst => seedEarlyCfg (some .read) live [] [] (seedEarlyRowEnd::dst)) ?_ ?_ word archive
  · intro symbol src dst
    simp only [FinTM2.step,steinerSeedEarlyValuesMachine,seedEarlyCfg,TM2.step,TM2.stepAux,seedEarlyProgram,
      seedEarlyCopy,seedEarlyPop,seedEarlyKeep,seedEarlyNext,seedEarlyUpdate7,seedEarlyUpdate8]
    rfl
  · intro dst
    simp only [FinTM2.step,steinerSeedEarlyValuesMachine,seedEarlyCfg,TM2.step,TM2.stepAux,seedEarlyProgram,
      seedEarlyCopy,seedEarlyPop,seedEarlyKeep,seedEarlyNext,seedEarlyUpdate7,seedEarlyUpdate8]
    rfl

private def seedEarlyFeed (archive out live : List SeedEarlySymbol) :
    SeedEarlyRun (seedEarlyCfg (some .feed) live out [] archive)
      (seedEarlyCfg (some seedEarlyStart) live (archive.reverse++out) [] []) (archive.length+1) := by
  refine seedEarlyMove (fun src dst => seedEarlyCfg (some .feed) live dst [] src)
    (fun dst => seedEarlyCfg (some seedEarlyStart) live dst [] []) ?_ ?_ archive out
  · intro symbol src dst
    simp only [FinTM2.step,steinerSeedEarlyValuesMachine,seedEarlyCfg,TM2.step,TM2.stepAux,seedEarlyProgram,
      seedEarlyCopy,seedEarlyPop,seedEarlyKeep,seedEarlyNext,seedEarlyUpdate8,seedEarlyUpdate5]
    rfl
  · intro dst
    simp only [FinTM2.step,steinerSeedEarlyValuesMachine,seedEarlyCfg,TM2.step,TM2.stepAux,seedEarlyProgram,
      seedEarlyCopy,seedEarlyPop,seedEarlyKeep,seedEarlyNext,seedEarlyUpdate8]
    rfl

private def seedEarlyCollect (out archive live : List SeedEarlySymbol) :
    SeedEarlyRun (seedEarlyCfg (some .collect) live out [] archive)
      (seedEarlyCfg (some .finish) (seedEarlyFieldEnd::live) [] [] (out.reverse++archive)) (out.length+1) := by
  refine seedEarlyMove (fun src dst => seedEarlyCfg (some .collect) live src [] dst)
    (fun dst => seedEarlyCfg (some .finish) (seedEarlyFieldEnd::live) [] [] dst) ?_ ?_ out archive
  · intro symbol src dst
    simp only [FinTM2.step,steinerSeedEarlyValuesMachine,seedEarlyCfg,TM2.step,TM2.stepAux,seedEarlyProgram,
      seedEarlyCopy,seedEarlyPop,seedEarlyKeep,seedEarlyNext,seedEarlyUpdate5,seedEarlyUpdate8]
    rfl
  · intro dst
    simp only [FinTM2.step,steinerSeedEarlyValuesMachine,seedEarlyCfg,TM2.step,TM2.stepAux,seedEarlyProgram,
      seedEarlyCopy,seedEarlyPop,seedEarlyKeep,seedEarlyNext,seedEarlyUpdate5,seedEarlyUpdate0]
    rfl

private def seedEarlyFinish (word live : List SeedEarlySymbol) :
    SeedEarlyRun (seedEarlyCfg (some .finish) live [] [] word)
      (seedEarlyCfg none (word.reverse++live) [] [] []) (word.length+1) := by
  refine seedEarlyMove (fun src dst => seedEarlyCfg (some .finish) dst [] [] src)
    (fun dst => seedEarlyCfg none dst [] [] []) ?_ ?_ word live
  · intro symbol src dst
    simp only [FinTM2.step,steinerSeedEarlyValuesMachine,seedEarlyCfg,TM2.step,TM2.stepAux,seedEarlyProgram,
      seedEarlyCopy,seedEarlyPop,seedEarlyKeep,seedEarlyNext,seedEarlyUpdate8,seedEarlyUpdate0]
    rfl
  · intro dst
    simp only [FinTM2.step,steinerSeedEarlyValuesMachine,seedEarlyCfg,TM2.step,TM2.stepAux,seedEarlyProgram,
      seedEarlyCopy,seedEarlyPop,seedEarlyKeep,seedEarlyNext,seedEarlyStop,seedEarlyUpdate8]
    rfl

private theorem seedEarlyInit (word : List SeedEarlySymbol) :
    initList steinerSeedEarlyValuesMachine word = seedEarlyCfg (some .read) word [] [] [] := by
  apply congrArg (fun stk : Fin 9 → List SeedEarlySymbol =>
    (⟨some .read,seedEarlyInitial,stk⟩ : steinerSeedEarlyValuesMachine.Cfg))
  funext i
  fin_cases i <;> rfl

private theorem seedEarlyHalt (word : List SeedEarlySymbol) :
    haltList steinerSeedEarlyValuesMachine word = seedEarlyCfg none word [] [] [] := by
  apply congrArg (fun stk : Fin 9 → List SeedEarlySymbol =>
    (⟨none,seedEarlyInitial,stk⟩ : steinerSeedEarlyValuesMachine.Cfg))
  funext i
  fin_cases i <;> rfl

private def seedEarlyLow {w : ℕ} (values : List (Fin (2^w))) : List SeedEarlySymbol :=
  (encodeSteinerSeedValueWords values).map steinerGraphSeedWordSymbol

private theorem seedEarlyHigh_cons {w : ℕ} (value : Fin (2^w)) (rest : List (Fin (2^w))) :
    encodeSteinerGraphSeedEarlyWords (value::rest) =
      (List.ofFn ((uniformBitsEquiv w).symm value)).map seedEarlyBit++
        seedEarlyRowEnd::encodeSteinerGraphSeedEarlyWords rest := by
  simp only [encodeSteinerGraphSeedEarlyWords,List.flatMap_cons,List.append_assoc,List.singleton_append]
  rfl

private theorem seedEarlyLow_cons {w : ℕ} (value : Fin (2^w)) (rest : List (Fin (2^w))) :
    seedEarlyLow (value::rest) = ((List.ofFn ((uniformBitsEquiv w).symm value)).map seedEarlyBit).reverse++
      seedEarlyRowEnd::seedEarlyLow rest := by
  change (((steinerSeedValueWord value).map some++[none])++encodeSteinerSeedValueWords rest).map
    steinerGraphSeedWordSymbol = _
  simp only [steinerSeedValueWord,List.map_append,List.map_cons,List.map_map,
    Function.comp_def,List.append_assoc,List.singleton_append,List.map_reverse]
  rfl

private def seedEarlyReadRows {w : ℕ} (values : List (Fin (2^w))) (live archive : List SeedEarlySymbol) :
    SeedEarlyRun (seedEarlyCfg (some .read) (encodeSteinerGraphSeedEarlyWords values++seedEarlyFieldEnd::live) [] [] archive)
      (seedEarlyCfg (some .feed) live [] [] ((seedEarlyLow values).reverse++archive))
      (2*(encodeSteinerGraphSeedEarlyWords values).length+1) := by
  induction values generalizing archive with
  | nil => exact seedEarlyOne (seedEarlyReadFieldEnd live archive)
  | cons first values ih =>
    let word := List.ofFn ((uniformBitsEquiv w).symm first)
    let raw := word.map seedEarlyBit
    let trailing := encodeSteinerGraphSeedEarlyWords values++seedEarlyFieldEnd::live
    have read := seedEarlyReadWord word trailing [] archive
    rw [List.append_nil] at read
    have record := seedEarlyRecord raw.reverse trailing archive
    rw [List.reverse_reverse,List.length_reverse] at record
    have all := seedEarlyThen (seedEarlyThen read record) (ih (seedEarlyRowEnd::(raw++archive)))
    simp only [seedEarlyHigh_cons,seedEarlyLow_cons,List.reverse_append,List.reverse_cons,List.reverse_reverse,
      List.append_assoc,List.cons_append]
    refine ⟨all.toEvalsTo,all.steps_le_m.trans ?_⟩
    rw [show raw.length = word.length from List.length_map seedEarlyBit]
    simp only [List.length_append,List.length_cons,List.length_map]
    change word.length+1+(word.length+1)+(2*(encodeSteinerGraphSeedEarlyWords values).length+1) ≤
      2*(word.length+((encodeSteinerGraphSeedEarlyWords values).length+1))+1
    omega

private theorem seedEarlyMountedTapes (live word : List SeedEarlySymbol) (active : Fin 6 → List SeedEarlySymbol)
    (shape : ∀ i, active i = if i = 4 then word else []) :
    StackIndexEmbedding.tapesAt seedEarlySlots active (seedEarlyTapes live [] [] []) =
      seedEarlyTapes live word [] [] := by
  rw [← seedEarlyUpdate5 live [] [] [] word]
  change StackIndexEmbedding.tapesAt seedEarlySlots active _ = Function.update _ (seedEarlySlots 4) word
  funext j
  by_cases mounted : ∃ i, seedEarlySlots i = j
  · obtain ⟨i,rfl⟩ := mounted
    rw [StackIndexEmbedding.tapesAt_image,shape]
    by_cases same : i = 4
    · subst i
      simp
    · rw [ite_eq_right same,Function.update_of_ne (seedEarlySlots.injective.ne same)]
      fin_cases i <;> rfl
  · have outside : ∀ i, seedEarlySlots i ≠ j := fun i eq => mounted ⟨i,eq⟩
    rw [StackIndexEmbedding.tapesAt_extra _ _ _ outside,Function.update_of_ne ((outside 4).symm)]

private noncomputable def seedEarlyMount (live : List SeedEarlySymbol) (c : SeedEarlyBatch.Cfg) :
    steinerSeedEarlyValuesMachine.Cfg :=
  StackIndexEmbedding.configuration seedEarlySlots (seedEarlyTapes live [] [] [])
    (seedEarlyTag.returningConfiguration .collect c)

private theorem seedEarlyMountStep (live : List SeedEarlySymbol) {a b : SeedEarlyBatch.Cfg}
    (move : SeedEarlyBatch.step a = some b) :
    steinerSeedEarlyValuesMachine.step (seedEarlyMount live a) = some (seedEarlyMount live b) := by
  have tagged := seedEarlyTag.step_embedded_return .collect (base := SeedEarlyBatch.m)
    (host := seedEarlyInner) (fun _ => rfl) move
  have embedded := StackIndexEmbedding.step_on seedEarlySlots (base := seedEarlyInner)
    (seedEarlyTapes live [] [] []) (seedEarlyTag.returningConfiguration .collect a)
  rw [tagged] at embedded
  rcases a with ⟨label,r,tapes⟩
  cases label with
  | none => contradiction
  | some _ => exact embedded

private theorem seedEarlyMountInit (live : List SeedEarlySymbol) (word : List (Option Bool)) :
    seedEarlyMount live (initList SeedEarlyBatch word) =
      seedEarlyCfg (some seedEarlyStart) live (word.map steinerGraphSeedWordSymbol) [] [] := by
  apply congrArg (fun stk : Fin 9 → List SeedEarlySymbol =>
    (⟨some seedEarlyStart,seedEarlyInitial,stk⟩ : steinerSeedEarlyValuesMachine.Cfg))
  refine seedEarlyMountedTapes live (word.map steinerGraphSeedWordSymbol) _ ?_
  intro i
  change ((initList SeedEarlyBatch word).stk i).map steinerGraphSeedWordSymbol = _
  simp [initList,SeedEarlyBatch,steinerEndpointUnaryBatchMachine]
  split <;> rfl

private theorem seedEarlyMountHalt (live : List SeedEarlySymbol) (word : List (Option Bool)) :
    seedEarlyMount live (haltList SeedEarlyBatch word) =
      seedEarlyCfg (some .collect) live (word.map steinerGraphSeedWordSymbol) [] [] := by
  apply congrArg (fun stk : Fin 9 → List SeedEarlySymbol =>
    (⟨some .collect,seedEarlyInitial,stk⟩ : steinerSeedEarlyValuesMachine.Cfg))
  refine seedEarlyMountedTapes live (word.map steinerGraphSeedWordSymbol) _ ?_
  intro i
  change ((haltList SeedEarlyBatch word).stk i).map steinerGraphSeedWordSymbol = _
  simp [haltList,SeedEarlyBatch,steinerEndpointUnaryBatchMachine]
  split <;> rfl

/-- Exact ordered unary values with the graph decoder's data tag. -/
def encodeSteinerGraphSeedEarlyValues {w : ℕ} (values : List (Fin (2^w))) : List SeedEarlySymbol :=
  (encodeSteinerUnaryEndpointValues (values.map Fin.val)).map steinerGraphSeedWordSymbol

theorem encodeSteinerGraphSeedEarlyValues_length {w : ℕ} (values : List (Fin (2^w))) :
    (encodeSteinerGraphSeedEarlyValues values).length = (values.map Fin.val).sum+values.length := by
  rw [encodeSteinerGraphSeedEarlyValues,List.length_map,encodeSteinerUnaryEndpointValues_length,List.length_map]

private noncomputable def seedEarlyRunChild {w : ℕ} (values : List (Fin (2^w))) (live : List SeedEarlySymbol) :
    SeedEarlyRun (seedEarlyCfg (some seedEarlyStart) live (seedEarlyLow values) [] [])
      (seedEarlyCfg (some .collect) live (encodeSteinerGraphSeedEarlyValues values) [] [])
      (4*((w+1)*values.length)+5*(values.map Fin.val).sum+2) := by
  let run := steinerSeedValueWordsMachine_run values
  have trace := iterate_map_some (base := SeedEarlyBatch.step) (seedEarlyMount live)
    (fun move => seedEarlyMountStep live move) run.steps run.evals_in_steps
  change (flip bind steinerSeedEarlyValuesMachine.step)^[run.steps]
      (some (seedEarlyMount live (initList SeedEarlyBatch (encodeSteinerSeedValueWords values)))) =
    some (seedEarlyMount live (haltList SeedEarlyBatch (encodeSteinerUnaryEndpointValues (values.map Fin.val)))) at trace
  rw [seedEarlyMountInit,seedEarlyMountHalt] at trace
  exact ⟨⟨run.steps,trace⟩,run.steps_le_m⟩

/-- Convert the decoder's high-first rows on the native machine, keeping
the remaining packet intact. The transition count is independent of its
length and linear in the early frame plus its total unary output value. -/
noncomputable def steinerSeedEarlyValuesMachine_run {w : ℕ} (values : List (Fin (2^w))) (live : List SeedEarlySymbol) :
    TM2OutputsInTime steinerSeedEarlyValuesMachine
      (encodeSteinerGraphSeedEarlyWords values++steinerGraphSeedEarlyDivider::live)
      (some (encodeSteinerGraphSeedEarlyValues values++steinerGraphSeedEarlyDivider::live))
      (9*((w+1)*values.length)+7*(values.map Fin.val).sum+6) := by
  let low := seedEarlyLow values
  let out := encodeSteinerGraphSeedEarlyValues values
  have read := seedEarlyReadRows values live []
  rw [List.append_nil,encodeSteinerGraphSeedEarlyWords_length] at read
  have feed := seedEarlyFeed low.reverse [] live
  rw [List.reverse_reverse,List.append_nil,List.length_reverse] at feed
  have child := seedEarlyRunChild values live
  have collect := seedEarlyCollect out [] live
  rw [List.append_nil] at collect
  have finish := seedEarlyFinish out.reverse (seedEarlyFieldEnd::live)
  rw [List.reverse_reverse,List.length_reverse] at finish
  have all := seedEarlyThen (seedEarlyThen (seedEarlyThen (seedEarlyThen read feed) child) collect) finish
  change EvalsToInTime steinerSeedEarlyValuesMachine.step (initList steinerSeedEarlyValuesMachine _)
    (some (haltList steinerSeedEarlyValuesMachine _)) _
  rw [seedEarlyInit,seedEarlyHalt]
  refine ⟨all.toEvalsTo,all.steps_le_m.trans ?_⟩
  change 2*((w+1)*values.length)+1+(low.length+1)+(4*((w+1)*values.length)+5*(values.map Fin.val).sum+2)+
    (out.length+1)+(out.length+1) ≤ _
  have lowLength : low.length = (w+1)*values.length := by simp [low,seedEarlyLow,encodeSteinerSeedValueWords_length]
  rw [lowLength,show out.length = (values.map Fin.val).sum+values.length from encodeSteinerGraphSeedEarlyValues_length values]
  have rows : values.length ≤ (w+1)*values.length := by rw [Nat.add_mul,one_mul]; omega
  omega

/-- An exhausted sampler leaves the native early-field machine with no input. -/
def steinerSeedEarlyValuesMachine_empty :
    TM2OutputsInTime steinerSeedEarlyValuesMachine [] (some []) 1 := by
  change EvalsToInTime steinerSeedEarlyValuesMachine.step (initList steinerSeedEarlyValuesMachine [])
    (some (haltList steinerSeedEarlyValuesMachine [])) 1
  rw [seedEarlyInit,seedEarlyHalt]
  apply seedEarlyOne
  simp only [FinTM2.step,steinerSeedEarlyValuesMachine,seedEarlyCfg,TM2.step,TM2.stepAux,seedEarlyProgram,
    seedEarlyPop,seedEarlyKeep,seedEarlyStop,seedEarlyUpdate0]
  rfl

/-- A fully sampled but exhausted decoder preserves its boundary and external tape. -/
def steinerSeedEarlyValuesMachine_exhausted (live : List SeedEarlySymbol) :
    TM2OutputsInTime steinerSeedEarlyValuesMachine (Sum.inl ()::live) (some (Sum.inl ()::live)) 1 := by
  change EvalsToInTime steinerSeedEarlyValuesMachine.step (initList steinerSeedEarlyValuesMachine _)
    (some (haltList steinerSeedEarlyValuesMachine _)) 1
  rw [seedEarlyInit,seedEarlyHalt]
  apply seedEarlyOne
  simp only [FinTM2.step,steinerSeedEarlyValuesMachine,seedEarlyCfg,TM2.step,TM2.stepAux,seedEarlyProgram,
    seedEarlyPop,seedEarlyKeep,seedEarlyStop,seedEarlyUpdate0]
  rfl

private theorem seedEarlySumBound {w : ℕ} (values : List (Fin (2^w))) (cap : ℕ)
    (bounded : ∀ v ∈ values, v.val < cap) : (values.map Fin.val).sum ≤ values.length*cap := by
  induction values with
  | nil => simp
  | cons value rest ih =>
    have first := (bounded value List.mem_cons_self).le
    have later := ih (fun v mem => bounded v (List.mem_cons_of_mem _ mem))
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
    omega

/-- At a fixed height, the graph's original vertex count bounds the
cost of replacing every early fair word by its exact unary value. -/
noncomputable def steinerSeedEarlyValuesMachine_graph {n : ℕ} (G : Arcs (Fin n)) (height : ℕ)
    (values : List (Fin (2^((forestScale G height).log2+1)))) (live : List SeedEarlySymbol) :
    TM2OutputsInTime steinerSeedEarlyValuesMachine
      (encodeSteinerGraphSeedEarlyWords values++steinerGraphSeedEarlyDivider::live)
      (some (encodeSteinerGraphSeedEarlyValues values++steinerGraphSeedEarlyDivider::live))
      (9*(encodeSteinerGraphSeedEarlyWords values).length+7*(values.length*steinerForestSeedValueBound n height)+6) := by
  have run := steinerSeedEarlyValuesMachine_run values live
  have cap := seedEarlySumBound values (steinerForestSeedValueBound n height)
    (fun value _ => steinerForestSeedValueBound_lt G height value)
  refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
  rw [encodeSteinerGraphSeedEarlyWords_length]
  omega

/-- Keep the original packet from the early delimiter onward, and put
the exact unary early values in front. -/
def encodeSteinerGraphSeedEarlyValuesPacket {w n m : ℕ} (fields : SteinerSeedFieldLists w n m)
    (trailer : List SeedEarlySymbol) : List SeedEarlySymbol :=
  let packet : List SeedEarlySymbol := (encodeSteinerPreparedSeedFields fields).map Sum.inr
  encodeSteinerGraphSeedEarlyValues fields.1++steinerGraphSeedEarlyDivider::
    (packet.drop ((encodeSteinerGraphSeedEarlyWords fields.1).length+1)++trailer)

/-- The machine runs directly on a successful prepared decoder packet.
All later fields and any appended external tape agree symbol for symbol. -/
noncomputable def steinerSeedEarlyValuesMachine_decoded {w n m : ℕ} (fields : SteinerSeedFieldLists w n m)
    (trailer : List SeedEarlySymbol) :
    TM2OutputsInTime steinerSeedEarlyValuesMachine
      ((encodeSteinerPreparedSeedFields fields).map Sum.inr++trailer)
      (some (encodeSteinerGraphSeedEarlyValuesPacket fields trailer))
      (9*((w+1)*fields.1.length)+7*(fields.1.map Fin.val).sum+6) := by
  have same := congrArg (fun packet : List SeedEarlySymbol => packet++trailer)
    (encodeSteinerPreparedSeedFields_earlyPrefix fields)
  simp only [List.append_assoc,List.cons_append] at same
  rw [same]
  exact steinerSeedEarlyValuesMachine_run _ _

end OnlineReachabilityPreservers
