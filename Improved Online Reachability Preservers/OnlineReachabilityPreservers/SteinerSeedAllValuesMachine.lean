import OnlineReachabilityPreservers.SteinerSeedIndexValuesMachine

/-! Convert the two successive index fields of the native startup packet. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev SeedAllSymbol := SteinerGraphSeedStartSymbol
private abbrev SeedAllIndex := steinerSeedIndexValuesMachine

private instance : Fintype SeedAllIndex.Λ := SeedAllIndex.ΛFin
private instance : Fintype SeedAllIndex.σ := SeedAllIndex.σFin

private inductive SeedAllLabel where
  | early | hubs (label : SeedAllIndex.Λ) | hubResult | arcs (label : SeedAllIndex.Λ) | restore
  deriving Fintype

private abbrev SeedAllRegister := Option SeedAllSymbol × SeedAllIndex.σ
private abbrev SeedAllCode := StackMachineTag.Program (Fin 7) SeedAllSymbol SeedAllLabel SeedAllRegister

private def seedAllInitial : SeedAllRegister := (none,SeedAllIndex.initialState)
private def seedAllBoundary : SeedAllSymbol := Sum.inl ()
private def seedAllHubDivider := steinerSeedIndexFieldEnd false
private def seedAllHubStart : SeedAllLabel := .hubs SeedAllIndex.main
private def seedAllArcStart : SeedAllLabel := .arcs SeedAllIndex.main

private def seedAllNext (label : SeedAllLabel) : SeedAllCode :=
  load (fun _ => seedAllInitial) (goto fun _ => label)
private def seedAllStop : SeedAllCode := load (fun _ => seedAllInitial) halt
private def seedAllPop (slot : Fin 7) (rest : SeedAllCode) : SeedAllCode :=
  pop slot (fun _ symbol => (symbol,SeedAllIndex.initialState)) rest
private def seedAllKeep (slot : Fin 7) (rest : SeedAllCode) : SeedAllCode :=
  push slot (fun r => r.1.getD seedAllBoundary) rest

private def seedAllTag (arcField : Bool) :
    StackMachineTag SeedAllSymbol SeedAllSymbol SeedAllIndex.Λ SeedAllLabel SeedAllIndex.σ SeedAllRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister r := (none,r)
  readRegister r := r.2
  writeLabel := if arcField then SeedAllLabel.arcs else SeedAllLabel.hubs
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def seedAllSlots : Fin 6 ↪ Fin 7 := ⟨Fin.castSucc,Fin.castSucc_injective 6⟩

private def seedAllInner : SeedAllLabel → StackMachineTag.Program (Fin 6) SeedAllSymbol SeedAllLabel SeedAllRegister
  | .hubs label => (seedAllTag false).returningStatement .hubResult (SeedAllIndex.m label)
  | .arcs label => (seedAllTag true).returningStatement .restore (SeedAllIndex.m label)
  | _ => halt

private def seedAllProgram : SeedAllLabel → SeedAllCode
  | .early => seedAllPop 0 <| branch (fun r => decide (r.1 = some seedAllBoundary))
      (seedAllKeep 0 seedAllStop)
      (branch (fun r => r.1.isSome)
        (seedAllKeep 6 <| branch (fun r => decide (r.1 = some steinerGraphSeedEarlyDivider))
          (seedAllNext seedAllHubStart) (seedAllNext .early))
        seedAllStop)
  | .hubs label => StackIndexEmbedding.statement seedAllSlots (seedAllInner (.hubs label))
  | .hubResult => seedAllPop 0 <| branch (fun r => r.1.isSome)
      (seedAllKeep 6 <| branch (fun r => decide (r.1 = some seedAllHubDivider))
        (seedAllNext seedAllArcStart) (seedAllNext .hubResult)) seedAllStop
  | .arcs label => StackIndexEmbedding.statement seedAllSlots (seedAllInner (.arcs label))
  | .restore => seedAllPop 6 <| branch (fun r => r.1.isSome)
      (seedAllKeep 0 (seedAllNext .restore)) seedAllStop

/-- Keep the early unary values while converting the hub and arc fields
in turn. Return the exact counts, field boundaries and both suffixes. -/
abbrev steinerSeedAllValuesMachine : FinTM2 where
  K := Fin 7
  k₀ := 0
  k₁ := 0
  Γ _ := SeedAllSymbol
  Λ := SeedAllLabel
  main := .early
  σ := SeedAllRegister
  initialState := seedAllInitial
  m := seedAllProgram

/-- The exact startup packet with the three choice fields in unary. -/
def encodeSteinerGraphSeedAllValuesPacket {w n m : ℕ} (fields : SteinerSeedFieldLists w n m)
    (trailer : List SeedAllSymbol) : List SeedAllSymbol :=
  encodeSteinerGraphSeedEarlyValues fields.1++steinerGraphSeedEarlyDivider::
    (encodeSteinerSeedIndexUnaryField fields.2.1++steinerSeedIndexFieldEnd false::
      (encodeSteinerSeedIndexUnaryField fields.2.2.1++steinerSeedIndexFieldEnd true::
        (fields.2.2.2.map (fun bit => steinerGraphSeedWordSymbol (some bit))++trailer)))

private def seedAllTapes (word archive : List SeedAllSymbol) : Fin 7 → List SeedAllSymbol := ![word,[],[],[],[],[],archive]
private def seedAllCfg (label : Option SeedAllLabel) (word archive : List SeedAllSymbol) : steinerSeedAllValuesMachine.Cfg :=
  ⟨label,seedAllInitial,seedAllTapes word archive⟩

private abbrev SeedAllRun (a b : steinerSeedAllValuesMachine.Cfg) (time : ℕ) :=
  EvalsToInTime steinerSeedAllValuesMachine.step a (some b) time

private def seedAllOne {a b : steinerSeedAllValuesMachine.Cfg}
    (step : steinerSeedAllValuesMachine.step a = some b) : SeedAllRun a b 1 := ⟨⟨1,step⟩,le_rfl⟩

private def seedAllThen {a b c : steinerSeedAllValuesMachine.Cfg} {x y : ℕ}
    (left : SeedAllRun a b x) (right : SeedAllRun b c y) : SeedAllRun a c (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ left right

private theorem seedAllUpdate0 (word archive new : List SeedAllSymbol) :
    Function.update (seedAllTapes word archive) 0 new = seedAllTapes new archive := by
  funext i
  fin_cases i <;> rfl

private theorem seedAllUpdate6 (word archive new : List SeedAllSymbol) :
    Function.update (seedAllTapes word archive) 6 new = seedAllTapes word new := by
  funext i
  fin_cases i <;> rfl

private theorem seedAllInit (word : List SeedAllSymbol) :
    initList steinerSeedAllValuesMachine word = seedAllCfg (some .early) word [] := by
  apply congrArg (fun stk : Fin 7 → List SeedAllSymbol =>
    (⟨some .early,seedAllInitial,stk⟩ : steinerSeedAllValuesMachine.Cfg))
  funext i
  fin_cases i <;> rfl

private theorem seedAllHalt (word : List SeedAllSymbol) :
    haltList steinerSeedAllValuesMachine word = seedAllCfg none word [] := by
  apply congrArg (fun stk : Fin 7 → List SeedAllSymbol =>
    (⟨none,seedAllInitial,stk⟩ : steinerSeedAllValuesMachine.Cfg))
  funext i
  fin_cases i <;> rfl

private def seedAllArchive (label next : SeedAllLabel) (delimiter : SeedAllSymbol)
    (eligible : SeedAllSymbol → Prop)
    (step : ∀ symbol remaining archive, eligible symbol →
      steinerSeedAllValuesMachine.step (seedAllCfg (some label) (symbol::remaining) archive) =
        some (seedAllCfg (some label) remaining (symbol::archive)))
    (finish : ∀ remaining archive,
      steinerSeedAllValuesMachine.step (seedAllCfg (some label) (delimiter::remaining) archive) =
        some (seedAllCfg (some next) remaining (delimiter::archive)))
    (word remaining archive : List SeedAllSymbol) (valid : ∀ symbol ∈ word, eligible symbol) :
    SeedAllRun (seedAllCfg (some label) (word++delimiter::remaining) archive)
      (seedAllCfg (some next) remaining (delimiter::(word.reverse++archive))) (word.length+1) := by
  induction word generalizing archive with
  | nil => exact seedAllOne (finish remaining archive)
  | cons symbol word ih =>
    have first := seedAllOne (step symbol (word++delimiter::remaining) archive (valid _ List.mem_cons_self))
    have later := ih (symbol::archive) (fun s inside => valid s (List.mem_cons_of_mem _ inside))
    simpa only [List.cons_append,List.reverse_cons,List.append_assoc,List.singleton_append,List.nil_append,
      List.length_cons,Nat.add_comm] using seedAllThen first later

private theorem seedAllEarlyStep (symbol : SeedAllSymbol) (remaining archive : List SeedAllSymbol)
    (valid : symbol ≠ seedAllBoundary ∧ symbol ≠ steinerGraphSeedEarlyDivider) :
    steinerSeedAllValuesMachine.step (seedAllCfg (some .early) (symbol::remaining) archive) =
      some (seedAllCfg (some .early) remaining (symbol::archive)) := by
  simp only [FinTM2.step,steinerSeedAllValuesMachine,seedAllCfg,TM2.step,TM2.stepAux,seedAllProgram,
    seedAllPop,seedAllKeep,seedAllNext,seedAllStop]
  change some (TM2.stepAux
    (branch (fun r : SeedAllRegister => decide (r.1 = some seedAllBoundary))
      (seedAllKeep 0 seedAllStop)
      (branch (fun r => r.1.isSome)
        (seedAllKeep 6 <| branch (fun r => decide (r.1 = some steinerGraphSeedEarlyDivider))
          (seedAllNext seedAllHubStart) (seedAllNext .early)) seedAllStop))
    (some symbol,SeedAllIndex.initialState)
    (Function.update (seedAllTapes (symbol::remaining) archive) 0 remaining)) = _
  have outer : decide (some symbol = some seedAllBoundary) = false :=
    decide_eq_false_iff_not.mpr (fun equal => valid.1 (Option.some.inj equal))
  have early : decide (some symbol = some steinerGraphSeedEarlyDivider) = false :=
    decide_eq_false_iff_not.mpr (fun equal => valid.2 (Option.some.inj equal))
  simp only [TM2.stepAux,outer,early,Bool.cond_false,Bool.cond_true,Option.isSome_some,Option.getD_some,
    seedAllKeep,seedAllNext,seedAllUpdate0,seedAllUpdate6]
  rfl

private theorem seedAllEarlyEnd (remaining archive : List SeedAllSymbol) :
    steinerSeedAllValuesMachine.step (seedAllCfg (some .early) (steinerGraphSeedEarlyDivider::remaining) archive) =
      some (seedAllCfg (some seedAllHubStart) remaining (steinerGraphSeedEarlyDivider::archive)) := by
  simp only [FinTM2.step,steinerSeedAllValuesMachine,seedAllCfg,TM2.step,TM2.stepAux,seedAllProgram,
    seedAllPop,seedAllKeep,seedAllNext,seedAllStop,seedAllUpdate0,seedAllUpdate6]
  rfl

private theorem seedAllHubStep (symbol : SeedAllSymbol) (remaining archive : List SeedAllSymbol)
    (valid : symbol ≠ seedAllHubDivider) :
    steinerSeedAllValuesMachine.step (seedAllCfg (some .hubResult) (symbol::remaining) archive) =
      some (seedAllCfg (some .hubResult) remaining (symbol::archive)) := by
  simp only [FinTM2.step,steinerSeedAllValuesMachine,seedAllCfg,TM2.step,TM2.stepAux,seedAllProgram,
    seedAllPop,seedAllKeep,seedAllNext,seedAllStop]
  change some (TM2.stepAux (branch (fun r : SeedAllRegister => decide (r.1 = some seedAllHubDivider))
      (seedAllNext seedAllArcStart) (seedAllNext .hubResult)) (some symbol,SeedAllIndex.initialState)
    (Function.update (Function.update (seedAllTapes (symbol::remaining) archive) 0 remaining) 6 (symbol::archive))) = _
  have hub : decide (some symbol = some seedAllHubDivider) = false :=
    decide_eq_false_iff_not.mpr (fun equal => valid (Option.some.inj equal))
  simp only [TM2.stepAux,hub,Bool.cond_false,seedAllNext,seedAllUpdate0,seedAllUpdate6]
  rfl

private theorem seedAllHubEnd (remaining archive : List SeedAllSymbol) :
    steinerSeedAllValuesMachine.step (seedAllCfg (some .hubResult) (seedAllHubDivider::remaining) archive) =
      some (seedAllCfg (some seedAllArcStart) remaining (seedAllHubDivider::archive)) := by
  simp only [FinTM2.step,steinerSeedAllValuesMachine,seedAllCfg,TM2.step,TM2.stepAux,seedAllProgram,
    seedAllPop,seedAllKeep,seedAllNext,seedAllStop,seedAllUpdate0,seedAllUpdate6]
  rfl

private theorem seedAllRestoreStep (symbol : SeedAllSymbol) (word archive : List SeedAllSymbol) :
    steinerSeedAllValuesMachine.step (seedAllCfg (some .restore) word (symbol::archive)) =
      some (seedAllCfg (some .restore) (symbol::word) archive) := by
  simp only [FinTM2.step,steinerSeedAllValuesMachine,seedAllCfg,TM2.step,TM2.stepAux,seedAllProgram,
    seedAllPop,seedAllKeep,seedAllNext,seedAllStop,seedAllUpdate0,seedAllUpdate6]
  rfl

private theorem seedAllRestoreEnd (word : List SeedAllSymbol) :
    steinerSeedAllValuesMachine.step (seedAllCfg (some .restore) word []) =
      some (seedAllCfg none word []) := by
  simp only [FinTM2.step,steinerSeedAllValuesMachine,seedAllCfg,TM2.step,TM2.stepAux,seedAllProgram,
    seedAllPop,seedAllKeep,seedAllNext,seedAllStop,seedAllUpdate6]
  rfl

private def seedAllRestore (word archive : List SeedAllSymbol) :
    SeedAllRun (seedAllCfg (some .restore) word archive) (haltList steinerSeedAllValuesMachine (archive.reverse++word))
      (archive.length+1) := by
  rw [seedAllHalt]
  induction archive generalizing word with
  | nil => exact seedAllOne (seedAllRestoreEnd word)
  | cons symbol archive ih =>
    have one := seedAllOne (seedAllRestoreStep symbol word archive)
    simpa only [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,Nat.add_comm] using
      seedAllThen one (ih (symbol::word))

private theorem seedAllEarlyEligible {w : ℕ} (values : List (Fin (2^w))) (symbol : SeedAllSymbol)
    (inside : symbol ∈ encodeSteinerGraphSeedEarlyValues values) :
    symbol ≠ seedAllBoundary ∧ symbol ≠ steinerGraphSeedEarlyDivider := by
  rw [encodeSteinerGraphSeedEarlyValues,List.mem_map] at inside
  obtain ⟨symbol,_,rfl⟩ := inside
  simp [seedAllBoundary,steinerGraphSeedEarlyDivider,steinerGraphSeedWordSymbol]

private theorem seedAllHubEligible {n : ℕ} (values : List (Fin n × ℕ)) (symbol : SeedAllSymbol)
    (inside : symbol ∈ encodeSteinerSeedIndexUnaryField values) :
    symbol ≠ seedAllHubDivider := by
  rw [encodeSteinerSeedIndexUnaryField,List.mem_flatMap] at inside
  obtain ⟨⟨value,count⟩,_,inside⟩ := inside
  change symbol ∈ List.replicate value.val (steinerGraphSeedWordSymbol (some true))++
    steinerGraphSeedWordSymbol none::(List.replicate count (steinerGraphSeedWordSymbol none)++
      [Sum.inr (Sum.inr (Sum.inl false))]) at inside
  simp only [List.mem_append,List.mem_replicate,List.mem_cons,List.not_mem_nil,or_false] at inside
  rcases inside with ⟨_,rfl⟩ | rfl | ⟨_,rfl⟩ | rfl <;>
    simp [seedAllHubDivider,steinerSeedIndexFieldEnd,steinerGraphSeedWordSymbol]

private def seedAllCallStart (arcField : Bool) : SeedAllLabel :=
  if arcField then seedAllArcStart else seedAllHubStart
private def seedAllReturn (arcField : Bool) : SeedAllLabel :=
  if arcField then .restore else .hubResult

private theorem seedAllMountedTapes (word archive : List SeedAllSymbol) (active : Fin 6 → List SeedAllSymbol)
    (shape : ∀ i, active i = if i = 0 then word else []) :
    StackIndexEmbedding.tapesAt seedAllSlots active (seedAllTapes [] archive) = seedAllTapes word archive := by
  rw [← seedAllUpdate0 [] archive word]
  change StackIndexEmbedding.tapesAt seedAllSlots active _ = Function.update _ (seedAllSlots 0) word
  funext j
  by_cases mounted : ∃ i, seedAllSlots i = j
  · obtain ⟨i,rfl⟩ := mounted
    rw [StackIndexEmbedding.tapesAt_image,shape]
    by_cases same : i = 0
    · subst i
      simp
    · rw [ite_eq_right same,Function.update_of_ne (seedAllSlots.injective.ne same)]
      fin_cases i <;> rfl
  · have outside : ∀ i, seedAllSlots i ≠ j := fun i eq => mounted ⟨i,eq⟩
    rw [StackIndexEmbedding.tapesAt_extra _ _ _ outside,Function.update_of_ne ((outside 0).symm)]

private noncomputable def seedAllMount (arcField : Bool) (archive : List SeedAllSymbol) (c : SeedAllIndex.Cfg) :
    steinerSeedAllValuesMachine.Cfg :=
  StackIndexEmbedding.configuration seedAllSlots (seedAllTapes [] archive)
    ((seedAllTag arcField).returningConfiguration (seedAllReturn arcField) c)

private theorem seedAllChildStep (arcField : Bool) (archive : List SeedAllSymbol) {a b : SeedAllIndex.Cfg}
    (move : SeedAllIndex.step a = some b) :
    steinerSeedAllValuesMachine.step (seedAllMount arcField archive a) = some (seedAllMount arcField archive b) := by
  have tagged := (seedAllTag arcField).step_embedded_return (seedAllReturn arcField) (base := SeedAllIndex.m)
    (host := seedAllInner) (by cases arcField <;> intro label <;> rfl) move
  have embedded := StackIndexEmbedding.step_on seedAllSlots (base := seedAllInner)
    (seedAllTapes [] archive) ((seedAllTag arcField).returningConfiguration (seedAllReturn arcField) a)
  rw [tagged] at embedded
  rcases a with ⟨label,reg,tapes⟩
  cases label with
  | none => contradiction
  | some _ => cases arcField <;> exact embedded

private theorem seedAllChildInit (arcField : Bool) (archive word : List SeedAllSymbol) :
    seedAllMount arcField archive (initList SeedAllIndex word) =
      seedAllCfg (some (seedAllCallStart arcField)) word archive := by
  have tapes := seedAllMountedTapes word archive
    (fun i => ((initList SeedAllIndex word).stk i).map id) (by
      intro i
      rw [List.map_id]
      rfl)
  cases arcField
  · exact congrArg (fun stk : Fin 7 → List SeedAllSymbol =>
      (⟨some seedAllHubStart,seedAllInitial,stk⟩ : steinerSeedAllValuesMachine.Cfg)) tapes
  · exact congrArg (fun stk : Fin 7 → List SeedAllSymbol =>
      (⟨some seedAllArcStart,seedAllInitial,stk⟩ : steinerSeedAllValuesMachine.Cfg)) tapes

private theorem seedAllChildHalt (arcField : Bool) (archive word : List SeedAllSymbol) :
    seedAllMount arcField archive (haltList SeedAllIndex word) =
      seedAllCfg (some (seedAllReturn arcField)) word archive := by
  apply congrArg (fun stk : Fin 7 → List SeedAllSymbol =>
    (⟨some (seedAllReturn arcField),seedAllInitial,stk⟩ : steinerSeedAllValuesMachine.Cfg))
  refine seedAllMountedTapes word archive _ ?_
  intro i
  change ((haltList SeedAllIndex word).stk i).map id = _
  rw [List.map_id]
  rfl

private noncomputable def seedAllRunChild {N : ℕ} (values : List (Fin N × ℕ)) (arcField : Bool)
    (trailer archive : List SeedAllSymbol) :
    SeedAllRun
      (seedAllCfg (some (seedAllCallStart arcField)) (encodeSteinerSeedIndexHighField values++steinerSeedIndexFieldEnd arcField::trailer) archive)
      (seedAllCfg (some (seedAllReturn arcField)) (encodeSteinerSeedIndexUnaryField values++steinerSeedIndexFieldEnd arcField::trailer) archive)
      ((6+5*N)*(encodeSteinerSeedIndexHighField values).length+2) := by
  let input := encodeSteinerSeedIndexHighField values++steinerSeedIndexFieldEnd arcField::trailer
  let output := encodeSteinerSeedIndexUnaryField values++steinerSeedIndexFieldEnd arcField::trailer
  let child := steinerSeedIndexValuesMachine_bounded values arcField trailer
  have trace := iterate_map_some (base := SeedAllIndex.step) (seedAllMount arcField archive)
    (fun move => seedAllChildStep arcField archive move) child.steps child.evals_in_steps
  change (flip bind steinerSeedAllValuesMachine.step)^[child.steps]
    (some (seedAllMount arcField archive (initList SeedAllIndex input))) =
      some (seedAllMount arcField archive (haltList SeedAllIndex output)) at trace
  rw [seedAllChildInit,seedAllChildHalt] at trace
  exact ⟨⟨child.steps,trace⟩,child.steps_le_m⟩

/-- At given populations, bound both native index conversions and every
copy of the already-unary early and hub fields. -/
def steinerSeedAllValuesTime {w n m : ℕ} (fields : SteinerSeedFieldLists w n m) : ℕ :=
  2*(encodeSteinerGraphSeedEarlyValues fields.1).length+
    (8+7*n)*(encodeSteinerSeedIndexHighField fields.2.1).length+
    (6+5*m)*(encodeSteinerSeedIndexHighField fields.2.2.1).length+9

/-- With the exact successful startup packet as input, convert the two
remaining fields while keeping the exact rejection counts and suffixes. -/
noncomputable def steinerSeedAllValuesMachine_run {w n m : ℕ} (fields : SteinerSeedFieldLists w n m)
    (trailer : List SeedAllSymbol) :
    TM2OutputsInTime steinerSeedAllValuesMachine (encodeSteinerGraphSeedEarlyValuesPacket fields trailer)
      (some (encodeSteinerGraphSeedAllValuesPacket fields trailer)) (steinerSeedAllValuesTime fields) := by
  obtain ⟨early,hubs,arcs,tail⟩ := fields
  let e := encodeSteinerGraphSeedEarlyValues early
  let hub := encodeSteinerSeedIndexUnaryField hubs
  let arcTail := tail.map (fun bit => steinerGraphSeedWordSymbol (some bit))++trailer
  let arcInput := encodeSteinerSeedIndexHighField arcs++steinerSeedIndexFieldEnd true::arcTail
  let hubInput := encodeSteinerSeedIndexHighField hubs++steinerSeedIndexFieldEnd false::arcInput
  let earlyArchive := steinerGraphSeedEarlyDivider::e.reverse
  let beforeArc := seedAllHubDivider::(hub.reverse++earlyArchive)
  have read := seedAllArchive .early seedAllHubStart steinerGraphSeedEarlyDivider
    (fun s => s ≠ seedAllBoundary ∧ s ≠ steinerGraphSeedEarlyDivider) seedAllEarlyStep seedAllEarlyEnd e hubInput []
    (seedAllEarlyEligible early)
  rw [List.append_nil] at read
  have hubChild := seedAllRunChild hubs false arcInput earlyArchive
  have saveHub := seedAllArchive .hubResult seedAllArcStart seedAllHubDivider
    (fun s => s ≠ seedAllHubDivider) seedAllHubStep seedAllHubEnd hub arcInput earlyArchive (seedAllHubEligible hubs)
  have arcChild := seedAllRunChild arcs true arcTail beforeArc
  have restore := seedAllRestore (encodeSteinerSeedIndexUnaryField arcs++steinerSeedIndexFieldEnd true::arcTail) beforeArc
  have frames : beforeArc.reverse++
      (encodeSteinerSeedIndexUnaryField arcs++steinerSeedIndexFieldEnd true::arcTail) =
        encodeSteinerGraphSeedAllValuesPacket (early,hubs,arcs,tail) trailer := by
    simp only [beforeArc,earlyArchive,List.reverse_cons,List.reverse_append,List.reverse_reverse,List.append_assoc,
      List.singleton_append,encodeSteinerGraphSeedAllValuesPacket]
    rfl
  rw [frames] at restore
  have all := seedAllThen (seedAllThen (seedAllThen (seedAllThen read hubChild) saveHub) arcChild) restore
  change EvalsToInTime steinerSeedAllValuesMachine.step (initList steinerSeedAllValuesMachine _)
    (some (haltList steinerSeedAllValuesMachine _)) _
  rw [seedAllInit,encodeSteinerGraphSeedEarlyValuesPacket_indexFields]
  refine ⟨all.toEvalsTo,all.steps_le_m.trans ?_⟩
  have hubOut := encodeSteinerSeedIndexUnaryField_length_le hubs
  simp only [beforeArc,earlyArchive,List.length_append,List.length_cons,List.length_reverse]
  change e.length+1+((6+5*n)*(encodeSteinerSeedIndexHighField hubs).length+2)+(hub.length+1)+
    ((6+5*m)*(encodeSteinerSeedIndexHighField arcs).length+2)+(hub.length+(e.length+1)+1+1) ≤
    2*e.length+(8+7*n)*(encodeSteinerSeedIndexHighField hubs).length+(6+5*m)*(encodeSteinerSeedIndexHighField arcs).length+9
  change hub.length ≤ (n+1)*(encodeSteinerSeedIndexHighField hubs).length at hubOut
  let width := (encodeSteinerSeedIndexHighField hubs).length
  have hubCost : (8+7*n)*width = (6+5*n)*width+2*((n+1)*width) := by ring
  change e.length+1+((6+5*n)*width+2)+(hub.length+1)+
    ((6+5*m)*(encodeSteinerSeedIndexHighField arcs).length+2)+(hub.length+(e.length+1)+1+1) ≤
      2*e.length+(8+7*n)*width+(6+5*m)*(encodeSteinerSeedIndexHighField arcs).length+9
  rw [hubCost]
  change hub.length ≤ (n+1)*width at hubOut
  omega

/-- An exhausted sampler stays empty. -/
def steinerSeedAllValuesMachine_empty : TM2OutputsInTime steinerSeedAllValuesMachine [] (some []) 1 := by
  change EvalsToInTime steinerSeedAllValuesMachine.step (initList steinerSeedAllValuesMachine [])
    (some (haltList steinerSeedAllValuesMachine [])) 1
  rw [seedAllInit,seedAllHalt]
  apply seedAllOne
  simp only [FinTM2.step,steinerSeedAllValuesMachine,seedAllCfg,TM2.step,TM2.stepAux,seedAllProgram,
    seedAllPop,seedAllKeep,seedAllStop,seedAllUpdate0]
  rfl

/-- A decoder-exhaustion marker and the complete external suffix pass through. -/
def steinerSeedAllValuesMachine_exhausted (tail : List SeedAllSymbol) :
    TM2OutputsInTime steinerSeedAllValuesMachine (Sum.inl ()::tail) (some (Sum.inl ()::tail)) 1 := by
  change EvalsToInTime steinerSeedAllValuesMachine.step (initList steinerSeedAllValuesMachine _)
    (some (haltList steinerSeedAllValuesMachine _)) 1
  rw [seedAllInit,seedAllHalt]
  apply seedAllOne
  simp only [FinTM2.step,steinerSeedAllValuesMachine,seedAllCfg,TM2.step,TM2.stepAux,seedAllProgram,
    seedAllPop,seedAllKeep,seedAllStop,seedAllUpdate0]
  rfl

/-- The two original index fields fit within the successful binary decoder packet. -/
theorem steinerSeedIndexFields_length_le {w n m : ℕ} (fields : SteinerSeedFieldLists w n m) :
    (encodeSteinerSeedIndexHighField fields.2.1).length+(encodeSteinerSeedIndexHighField fields.2.2.1).length ≤
      (encodeSteinerPreparedSeedFields fields).length := by
  let word : List SeedAllSymbol := (encodeSteinerPreparedSeedFields fields).map Sum.inr
  let early := encodeSteinerGraphSeedEarlyValues fields.1
  let high := encodeSteinerGraphSeedEarlyWords fields.1
  let original := word.drop (high.length+1)
  let suffix := fields.2.2.2.map (fun bit => steinerGraphSeedWordSymbol (some bit))
  let rest := encodeSteinerSeedIndexHighField fields.2.1++steinerSeedIndexFieldEnd false::
    (encodeSteinerSeedIndexHighField fields.2.2.1++steinerSeedIndexFieldEnd true::suffix)
  have packet := encodeSteinerGraphSeedEarlyValuesPacket_indexFields fields []
  change early++steinerGraphSeedEarlyDivider::(original++[]) =
    early++steinerGraphSeedEarlyDivider::(
      encodeSteinerSeedIndexHighField fields.2.1++steinerSeedIndexFieldEnd false::
        (encodeSteinerSeedIndexHighField fields.2.2.1++steinerSeedIndexFieldEnd true::(suffix++[]))) at packet
  simp only [List.append_nil] at packet
  have same : original = rest := (List.cons.inj (List.append_cancel_left packet)).2
  have length := congrArg List.length same
  simp only [original,word,rest,List.length_append,List.length_cons,List.length_drop,List.length_map] at length
  omega

end OnlineReachabilityPreservers
