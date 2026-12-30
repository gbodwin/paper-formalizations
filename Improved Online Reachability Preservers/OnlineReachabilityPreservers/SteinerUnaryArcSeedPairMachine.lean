import OnlineReachabilityPreservers.SteinerCanonicalArcSeedRows
import OnlineReachabilityPreservers.SteinerSeedIndexValuesMachine
import OnlineReachabilityPreservers.SteinerUnaryCanonicalArcMachine

/-! Pair canonical unary arc rows with the corresponding unary seed records. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev ArcSeedPairSymbol := SteinerGraphSeedStartSymbol

private inductive ArcSeedPairLabel where
  | archiveArcs | restoreArcs | choose | source | target | value | rejections | restoreResult
  deriving DecidableEq

private instance : Fintype ArcSeedPairLabel where
  elems := {.archiveArcs,.restoreArcs,.choose,.source,.target,.value,.rejections,.restoreResult}
  complete := by intro label; cases label <;> simp

private abbrev ArcSeedPairRegister := Option ArcSeedPairSymbol
private abbrev ArcSeedPairCode := StackMachineTag.Program (Fin 4) ArcSeedPairSymbol ArcSeedPairLabel ArcSeedPairRegister

private def arcSeedPairBoundary : ArcSeedPairSymbol := Sum.inl ()
private def arcSeedPairFieldEnd : ArcSeedPairSymbol := steinerGraphSeedWordSymbol none
private def arcSeedPairRowEnd : ArcSeedPairSymbol := Sum.inr (Sum.inr (Sum.inl false))
private def arcSeedPairTally : ArcSeedPairSymbol := steinerGraphSeedWordSymbol (some true)

private def arcSeedPairNext (label : ArcSeedPairLabel) : ArcSeedPairCode :=
  load (fun _ => none) (goto fun _ => label)
private def arcSeedPairStop : ArcSeedPairCode := load (fun _ => none) halt
private def arcSeedPairPop (tape : Fin 4) (rest : ArcSeedPairCode) : ArcSeedPairCode :=
  pop tape (fun _ symbol => symbol) rest
private def arcSeedPairKeep (tape : Fin 4) (rest : ArcSeedPairCode) : ArcSeedPairCode :=
  push tape (fun r => r.getD arcSeedPairBoundary) rest
private def arcSeedPairMove (src dst : Fin 4) (again : ArcSeedPairLabel) (last : ArcSeedPairCode) : ArcSeedPairCode :=
  arcSeedPairPop src <| branch Option.isSome (arcSeedPairKeep dst (arcSeedPairNext again)) last
private def arcSeedPairField (slot : Fin 4) (separator : ArcSeedPairSymbol) (again next : ArcSeedPairLabel) : ArcSeedPairCode :=
  arcSeedPairPop slot <| arcSeedPairKeep 3 <|
    branch (fun r => decide (r = some separator)) (arcSeedPairNext next) (arcSeedPairNext again)

private def arcSeedPairProgram : ArcSeedPairLabel → ArcSeedPairCode
  | .archiveArcs => arcSeedPairPop 0 <|
      branch (fun r => r.isSome && decide (r ≠ some arcSeedPairBoundary))
        (arcSeedPairKeep 1 (arcSeedPairNext .archiveArcs)) (arcSeedPairNext .restoreArcs)
  | .restoreArcs => arcSeedPairMove 1 2 .restoreArcs (arcSeedPairNext .choose)
  | .choose => peek 2 (fun _ symbol => symbol) <|
      branch Option.isSome (arcSeedPairNext .source) (arcSeedPairNext .restoreResult)
  | .source => arcSeedPairField 2 arcSeedPairFieldEnd .source .target
  | .target => arcSeedPairField 2 arcSeedPairFieldEnd .target .value
  | .value => arcSeedPairField 0 arcSeedPairFieldEnd .value .rejections
  | .rejections => arcSeedPairField 0 arcSeedPairRowEnd .rejections .choose
  | .restoreResult => arcSeedPairMove 3 0 .restoreResult arcSeedPairStop

/-- Pair one graph row and one seed record at a time in their order.
The native output keeps the arc-field delimiter and trailing data. -/
abbrev steinerUnaryArcSeedPairMachine : FinTM2 where
  K := Fin 4
  k₀ := 0
  k₁ := 0
  Γ _ := ArcSeedPairSymbol
  Λ := ArcSeedPairLabel
  main := .archiveArcs
  σ := ArcSeedPairRegister
  initialState := none
  m := arcSeedPairProgram

abbrev SteinerArcSeedPairRequest (population : ℕ) := List ((ℕ × ℕ) × (Fin population × ℕ))

private def arcSeedPairArcRows (arcs : List (ℕ × ℕ)) : List ArcSeedPairSymbol :=
  (encodeSteinerUnaryArcRows arcs).map steinerGraphSeedWordSymbol

/-- The input uses the native canonical arc and unary seed encodings. -/
def encodeSteinerUnaryArcSeedPairInput {N : ℕ} (rows : SteinerArcSeedPairRequest N) (tail : List ArcSeedPairSymbol) :
    List ArcSeedPairSymbol :=
  arcSeedPairArcRows (rows.map Prod.fst)++arcSeedPairBoundary::
    (encodeSteinerSeedIndexUnaryField (rows.map Prod.snd)++steinerSeedIndexFieldEnd true::tail)

/-- Four unary fields per row retain the arc endpoints, the selected
threshold, and its rejection count. -/
def encodeSteinerUnaryArcSeedPairedRows {N : ℕ} (rows : SteinerArcSeedPairRequest N) : List ArcSeedPairSymbol :=
  rows.flatMap fun (arc,record) => arcSeedPairArcRows [arc]++encodeSteinerSeedIndexUnaryField [record]

private def arcSeedPairTapes (live stored arcs output : List ArcSeedPairSymbol) : Fin 4 → List ArcSeedPairSymbol :=
  ![live,stored,arcs,output]
private def arcSeedPairCfg (label : Option ArcSeedPairLabel) (live stored arcs output : List ArcSeedPairSymbol) :
    steinerUnaryArcSeedPairMachine.Cfg := ⟨label,none,arcSeedPairTapes live stored arcs output⟩

private abbrev ArcSeedPairRun (a b : steinerUnaryArcSeedPairMachine.Cfg) (time : ℕ) :=
  EvalsToInTime steinerUnaryArcSeedPairMachine.step a (some b) time

private def arcSeedPairOne {a b : steinerUnaryArcSeedPairMachine.Cfg}
    (move : steinerUnaryArcSeedPairMachine.step a = some b) : ArcSeedPairRun a b 1 := ⟨⟨1,move⟩,le_rfl⟩

private def arcSeedPairThen {a b c : steinerUnaryArcSeedPairMachine.Cfg} {x y : ℕ}
    (first : ArcSeedPairRun a b x) (second : ArcSeedPairRun b c y) : ArcSeedPairRun a c (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ first second

private theorem arcSeedPairUpdate0 (live stored arcs output new : List ArcSeedPairSymbol) :
    Function.update (arcSeedPairTapes live stored arcs output) 0 new =
      arcSeedPairTapes new stored arcs output := by
  funext i
  fin_cases i <;> rfl

private theorem arcSeedPairUpdate1 (live stored arcs output new : List ArcSeedPairSymbol) :
    Function.update (arcSeedPairTapes live stored arcs output) 1 new =
      arcSeedPairTapes live new arcs output := by
  funext i
  fin_cases i <;> rfl

private theorem arcSeedPairUpdate2 (live stored arcs output new : List ArcSeedPairSymbol) :
    Function.update (arcSeedPairTapes live stored arcs output) 2 new =
      arcSeedPairTapes live stored new output := by
  funext i
  fin_cases i <;> rfl

private theorem arcSeedPairUpdate3 (live stored arcs output new : List ArcSeedPairSymbol) :
    Function.update (arcSeedPairTapes live stored arcs output) 3 new =
      arcSeedPairTapes live stored arcs new := by
  funext i
  fin_cases i <;> rfl

private theorem arcSeedPairArcCons (a b : ℕ) (arcs : List (ℕ × ℕ)) :
    arcSeedPairArcRows ((a,b)::arcs) =
      List.replicate a arcSeedPairTally++arcSeedPairFieldEnd::
        (List.replicate b arcSeedPairTally++arcSeedPairFieldEnd::arcSeedPairArcRows arcs) := by
  simp only [arcSeedPairArcRows,encodeSteinerUnaryArcRows_cons,List.map_append,List.map_replicate,List.map_cons,
    arcSeedPairTally,arcSeedPairFieldEnd]

private theorem arcSeedPairSeedCons {N : ℕ} (seed : Fin N × ℕ) (seeds : List (Fin N × ℕ)) :
    encodeSteinerSeedIndexUnaryField (seed::seeds) =
      List.replicate seed.1.val arcSeedPairTally++arcSeedPairFieldEnd::
        (List.replicate seed.2 arcSeedPairFieldEnd++arcSeedPairRowEnd::encodeSteinerSeedIndexUnaryField seeds) := by
  obtain ⟨value,rejections⟩ := seed
  simp only [encodeSteinerSeedIndexUnaryField,List.flatMap_cons,List.append_assoc,List.cons_append,List.nil_append]
  rfl

private theorem arcSeedPairReadArc (symbol : ArcSeedPairSymbol) (rest stored : List ArcSeedPairSymbol)
    (different : symbol ≠ arcSeedPairBoundary) :
    steinerUnaryArcSeedPairMachine.step (arcSeedPairCfg (some .archiveArcs) (symbol::rest) stored [] []) =
      some (arcSeedPairCfg (some .archiveArcs) rest (symbol::stored) [] []) := by
  simp only [FinTM2.step,steinerUnaryArcSeedPairMachine,arcSeedPairCfg,TM2.step,TM2.stepAux,arcSeedPairProgram,
    arcSeedPairPop,arcSeedPairKeep,arcSeedPairNext]
  change some (TM2.stepAux
    (branch (fun r : ArcSeedPairRegister => r.isSome && decide (r ≠ some arcSeedPairBoundary))
      (arcSeedPairKeep 1 (arcSeedPairNext .archiveArcs)) (arcSeedPairNext .restoreArcs))
    (some symbol) (Function.update (arcSeedPairTapes (symbol::rest) stored [] []) 0 rest)) = _
  have apart : decide (some symbol ≠ some arcSeedPairBoundary) = true :=
    decide_eq_true_eq.mpr (fun equal => different (Option.some.inj equal))
  simp only [TM2.stepAux,Option.isSome_some,Bool.true_and,apart,Bool.cond_true,arcSeedPairKeep,arcSeedPairNext,
    Option.getD_some,arcSeedPairUpdate0,arcSeedPairUpdate1]
  rfl

private theorem arcSeedPairReadArcEnd (rest stored : List ArcSeedPairSymbol) :
    steinerUnaryArcSeedPairMachine.step (arcSeedPairCfg (some .archiveArcs) (arcSeedPairBoundary::rest) stored [] []) =
      some (arcSeedPairCfg (some .restoreArcs) rest stored [] []) := by
  simp only [FinTM2.step,steinerUnaryArcSeedPairMachine,arcSeedPairCfg,TM2.step,TM2.stepAux,arcSeedPairProgram,
    arcSeedPairPop,arcSeedPairKeep,arcSeedPairNext,arcSeedPairUpdate0]
  rfl

private def arcSeedPairReadArcs (arcs rest stored : List ArcSeedPairSymbol) (separate : arcSeedPairBoundary ∉ arcs) :
    ArcSeedPairRun (arcSeedPairCfg (some .archiveArcs) (arcs++arcSeedPairBoundary::rest) stored [] [])
      (arcSeedPairCfg (some .restoreArcs) rest (arcs.reverse++stored) [] []) (arcs.length+1) := by
  induction arcs generalizing stored with
  | nil => exact arcSeedPairOne (arcSeedPairReadArcEnd rest stored)
  | cons symbol arcs ih =>
    have props : symbol ≠ arcSeedPairBoundary ∧ arcSeedPairBoundary ∉ arcs := by
      simpa only [List.mem_cons,not_or,ne_eq,eq_comm] using separate
    have first := arcSeedPairOne (arcSeedPairReadArc symbol (arcs++arcSeedPairBoundary::rest) stored props.1)
    simpa only [List.cons_append,List.reverse_cons,List.append_assoc,List.singleton_append,List.nil_append,List.length_cons,
      Nat.add_comm] using arcSeedPairThen first (ih (symbol::stored) props.2)

private def arcSeedPairCopyProof
    (entry : List ArcSeedPairSymbol → List ArcSeedPairSymbol → steinerUnaryArcSeedPairMachine.Cfg)
    (exit : List ArcSeedPairSymbol → steinerUnaryArcSeedPairMachine.Cfg)
    (step : ∀ s src dst, steinerUnaryArcSeedPairMachine.step (entry (s::src) dst) = some (entry src (s::dst)))
    (last : ∀ dst, steinerUnaryArcSeedPairMachine.step (entry [] dst) = some (exit dst))
    (src dst : List ArcSeedPairSymbol) :
    ArcSeedPairRun (entry src dst) (exit (src.reverse++dst)) (src.length+1) := by
  induction src generalizing dst with
  | nil => exact arcSeedPairOne (last dst)
  | cons s src ih =>
    simpa only [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,Nat.add_comm] using
      arcSeedPairThen (arcSeedPairOne (step s src dst)) (ih (s::dst))

private def arcSeedPairRestoreArcs (arcs word live : List ArcSeedPairSymbol) :
    ArcSeedPairRun (arcSeedPairCfg (some .restoreArcs) live arcs word [])
      (arcSeedPairCfg (some .choose) live [] (arcs.reverse++word) []) (arcs.length+1) := by
  refine arcSeedPairCopyProof (fun src dst => arcSeedPairCfg (some .restoreArcs) live src dst [])
    (fun dst => arcSeedPairCfg (some .choose) live [] dst []) ?_ ?_ arcs word
  · intro s src dst
    simp only [FinTM2.step,steinerUnaryArcSeedPairMachine,arcSeedPairCfg,TM2.step,TM2.stepAux,arcSeedPairProgram,
      arcSeedPairMove,arcSeedPairPop,arcSeedPairKeep,arcSeedPairNext,arcSeedPairUpdate1,arcSeedPairUpdate2]
    rfl
  · intro dst
    simp only [FinTM2.step,steinerUnaryArcSeedPairMachine,arcSeedPairCfg,TM2.step,TM2.stepAux,arcSeedPairProgram,
      arcSeedPairMove,arcSeedPairPop,arcSeedPairKeep,arcSeedPairNext,arcSeedPairUpdate1]
    rfl

private def arcSeedPairRestoreResult (output live : List ArcSeedPairSymbol) :
    ArcSeedPairRun (arcSeedPairCfg (some .restoreResult) live [] [] output)
      (arcSeedPairCfg none (output.reverse++live) [] [] []) (output.length+1) := by
  refine arcSeedPairCopyProof (fun src dst => arcSeedPairCfg (some .restoreResult) dst [] [] src)
    (fun dst => arcSeedPairCfg none dst [] [] []) ?_ ?_ output live
  · intro s src dst
    simp only [FinTM2.step,steinerUnaryArcSeedPairMachine,arcSeedPairCfg,TM2.step,TM2.stepAux,arcSeedPairProgram,
      arcSeedPairMove,arcSeedPairPop,arcSeedPairKeep,arcSeedPairNext,arcSeedPairUpdate3,arcSeedPairUpdate0]
    rfl
  · intro dst
    simp only [FinTM2.step,steinerUnaryArcSeedPairMachine,arcSeedPairCfg,TM2.step,TM2.stepAux,arcSeedPairProgram,
      arcSeedPairMove,arcSeedPairPop,arcSeedPairKeep,arcSeedPairNext,arcSeedPairStop,arcSeedPairUpdate3]
    rfl

private theorem arcSeedPairChoose (live arcs output : List ArcSeedPairSymbol) (available : arcs ≠ []) :
    steinerUnaryArcSeedPairMachine.step (arcSeedPairCfg (some .choose) live [] arcs output) =
      some (arcSeedPairCfg (some .source) live [] arcs output) := by
  cases arcs
  · contradiction
  · simp only [FinTM2.step,steinerUnaryArcSeedPairMachine,arcSeedPairCfg,TM2.step,TM2.stepAux,arcSeedPairProgram,
      arcSeedPairNext]
    rfl

private theorem arcSeedPairChooseEnd (live output : List ArcSeedPairSymbol) :
    steinerUnaryArcSeedPairMachine.step (arcSeedPairCfg (some .choose) live [] [] output) =
      some (arcSeedPairCfg (some .restoreResult) live [] [] output) := by
  simp only [FinTM2.step,steinerUnaryArcSeedPairMachine,arcSeedPairCfg,TM2.step,TM2.stepAux,arcSeedPairProgram,
    arcSeedPairNext]
  rfl

private def arcSeedPairFieldLabel (i : Fin 4) : ArcSeedPairLabel := ![.source,.target,.value,.rejections] i
private def arcSeedPairAfterLabel (i : Fin 4) : ArcSeedPairLabel := ![.target,.value,.rejections,.choose] i
private def arcSeedPairFieldTick (i : Fin 4) : ArcSeedPairSymbol :=
  ![arcSeedPairTally,arcSeedPairTally,arcSeedPairTally,arcSeedPairFieldEnd] i
private def arcSeedPairFieldDivider (i : Fin 4) : ArcSeedPairSymbol :=
  ![arcSeedPairFieldEnd,arcSeedPairFieldEnd,arcSeedPairFieldEnd,arcSeedPairRowEnd] i

private def arcSeedPairFieldCfg (i : Fin 4) (label : ArcSeedPairLabel)
    (field other archive : List ArcSeedPairSymbol) : steinerUnaryArcSeedPairMachine.Cfg :=
  if i.val < 2 then arcSeedPairCfg (some label) other [] field archive else arcSeedPairCfg (some label) field [] other archive

private theorem arcSeedPairFieldStep (i : Fin 4) (field other archive : List ArcSeedPairSymbol) :
    steinerUnaryArcSeedPairMachine.step
      (arcSeedPairFieldCfg i (arcSeedPairFieldLabel i) (arcSeedPairFieldTick i::field) other archive) =
      some (arcSeedPairFieldCfg i (arcSeedPairFieldLabel i) field other (arcSeedPairFieldTick i::archive)) := by
  fin_cases i <;>
    simp [FinTM2.step,steinerUnaryArcSeedPairMachine,arcSeedPairCfg,TM2.step,TM2.stepAux,arcSeedPairProgram,
      arcSeedPairFieldCfg,arcSeedPairFieldLabel,arcSeedPairFieldTick,arcSeedPairField,arcSeedPairPop,
      arcSeedPairKeep,arcSeedPairNext,arcSeedPairUpdate0,arcSeedPairUpdate2,arcSeedPairUpdate3] <;> rfl

private theorem arcSeedPairFieldLast (i : Fin 4) (field other archive : List ArcSeedPairSymbol) :
    steinerUnaryArcSeedPairMachine.step
      (arcSeedPairFieldCfg i (arcSeedPairFieldLabel i) (arcSeedPairFieldDivider i::field) other archive) =
      some (arcSeedPairFieldCfg i (arcSeedPairAfterLabel i) field other (arcSeedPairFieldDivider i::archive)) := by
  fin_cases i <;>
    simp [FinTM2.step,steinerUnaryArcSeedPairMachine,arcSeedPairCfg,TM2.step,TM2.stepAux,arcSeedPairProgram,
      arcSeedPairFieldCfg,arcSeedPairFieldLabel,arcSeedPairAfterLabel,arcSeedPairFieldDivider,arcSeedPairField,arcSeedPairPop,
      arcSeedPairKeep,arcSeedPairNext,arcSeedPairUpdate0,arcSeedPairUpdate2,arcSeedPairUpdate3] <;> rfl

private def arcSeedPairReadField (i : Fin 4) (count : ℕ) (field other archive : List ArcSeedPairSymbol) :
    ArcSeedPairRun
      (arcSeedPairFieldCfg i (arcSeedPairFieldLabel i)
        (List.replicate count (arcSeedPairFieldTick i)++arcSeedPairFieldDivider i::field) other archive)
      (arcSeedPairFieldCfg i (arcSeedPairAfterLabel i) field other
        (arcSeedPairFieldDivider i::(List.replicate count (arcSeedPairFieldTick i)++archive))) (count+1) := by
  induction count generalizing archive with
  | zero => exact arcSeedPairOne (arcSeedPairFieldLast i field other archive)
  | succ count ih =>
    let tick := arcSeedPairFieldTick i
    let trail := List.replicate count tick++arcSeedPairFieldDivider i::field
    have first := arcSeedPairOne (arcSeedPairFieldStep i trail other archive)
    have all := arcSeedPairThen first (ih (tick::archive))
    have tally : List.replicate count tick++tick::archive = List.replicate (count+1) tick++archive := by
      rw [List.replicate_succ',List.append_assoc,List.singleton_append]
    change ArcSeedPairRun _ (arcSeedPairFieldCfg i (arcSeedPairAfterLabel i) field other
      (arcSeedPairFieldDivider i::(List.replicate count tick++tick::archive))) _ at all
    rw [tally] at all
    simpa only [List.replicate_succ,List.cons_append,Nat.add_comm] using all

private theorem arcSeedPairArcsLength (a b : ℕ) (arcs : List (ℕ × ℕ)) :
    (arcSeedPairArcRows ((a,b)::arcs)).length = a+b+2+(arcSeedPairArcRows arcs).length := by
  rw [arcSeedPairArcCons]
  simp only [List.length_append,List.length_cons,List.length_replicate]
  omega

private theorem arcSeedPairSeedLength {N : ℕ} (seed : Fin N × ℕ) (seeds : List (Fin N × ℕ)) :
    (encodeSteinerSeedIndexUnaryField (seed::seeds)).length =
      seed.1.val+seed.2+2+(encodeSteinerSeedIndexUnaryField seeds).length := by
  rw [arcSeedPairSeedCons]
  simp only [List.length_append,List.length_cons,List.length_replicate]
  omega

private def arcSeedPairRows {N : ℕ} (rows : SteinerArcSeedPairRequest N) (tail output : List ArcSeedPairSymbol) :
    ArcSeedPairRun
      (arcSeedPairCfg (some .choose) (encodeSteinerSeedIndexUnaryField (rows.map Prod.snd)++steinerSeedIndexFieldEnd true::tail)
        [] (arcSeedPairArcRows (rows.map Prod.fst)) output)
      (arcSeedPairCfg (some .restoreResult) (steinerSeedIndexFieldEnd true::tail) [] []
        ((encodeSteinerUnaryArcSeedPairedRows rows).reverse++output))
      ((arcSeedPairArcRows (rows.map Prod.fst)).length+(encodeSteinerSeedIndexUnaryField (rows.map Prod.snd)).length+rows.length+1) := by
  induction rows generalizing output with
  | nil =>
    exact arcSeedPairOne (arcSeedPairChooseEnd (steinerSeedIndexFieldEnd true::tail) output)
  | cons row rows ih =>
    obtain ⟨⟨a,b⟩,value,count⟩ := row
    let A := arcSeedPairArcRows (rows.map Prod.fst)
    let S := encodeSteinerSeedIndexUnaryField (rows.map Prod.snd)
    let B := S++steinerSeedIndexFieldEnd true::tail
    let goalField := List.replicate b arcSeedPairTally++arcSeedPairFieldEnd::A
    let fullArc := List.replicate a arcSeedPairTally++arcSeedPairFieldEnd::goalField
    let rejectedField := List.replicate count arcSeedPairFieldEnd++arcSeedPairRowEnd::B
    let fullSeed := List.replicate value.val arcSeedPairTally++arcSeedPairFieldEnd::rejectedField
    let savedA := arcSeedPairFieldEnd::(List.replicate a arcSeedPairTally++output)
    let savedB := arcSeedPairFieldEnd::(List.replicate b arcSeedPairTally++savedA)
    let savedV := arcSeedPairFieldEnd::(List.replicate value.val arcSeedPairTally++savedB)
    let savedR := arcSeedPairRowEnd::(List.replicate count arcSeedPairFieldEnd++savedV)
    have choose := arcSeedPairOne (arcSeedPairChoose fullSeed fullArc output
      (by simp [fullArc,List.append_eq_nil_iff]))
    have source := arcSeedPairReadField 0 a goalField fullSeed output
    have target := arcSeedPairReadField 1 b A fullSeed savedA
    have record := arcSeedPairReadField 2 value.val rejectedField A savedB
    have rejections := arcSeedPairReadField 3 count B A savedV
    have first := arcSeedPairThen (arcSeedPairThen choose source) target
    have next := arcSeedPairThen (arcSeedPairThen first record) rejections
    have all := arcSeedPairThen next (ih savedR)
    have left : arcSeedPairArcRows (((a,b),(value,count))::rows |>.map Prod.fst) = fullArc := by
      simp only [List.map_cons,arcSeedPairArcCons,fullArc,goalField,A]
    have right : encodeSteinerSeedIndexUnaryField ((((a,b),(value,count))::rows).map Prod.snd)++
        steinerSeedIndexFieldEnd true::tail = fullSeed := by
      simp only [List.map_cons,arcSeedPairSeedCons,List.append_assoc,List.cons_append,fullSeed,rejectedField,B,S]
    have exactOutput : (encodeSteinerUnaryArcSeedPairedRows (((a,b),(value,count))::rows)).reverse++output =
        (encodeSteinerUnaryArcSeedPairedRows rows).reverse++savedR := by
      simp only [encodeSteinerUnaryArcSeedPairedRows,List.flatMap_cons,arcSeedPairArcCons,arcSeedPairSeedCons,
        List.reverse_append,List.reverse_cons,List.reverse_replicate,List.append_assoc,List.cons_append,List.nil_append,
        savedR,savedV,savedB,savedA]
      rfl
    rw [left,right,exactOutput]
    refine ⟨all.toEvalsTo,all.steps_le_m.trans ?_⟩
    simp only [fullArc,goalField,List.map_cons,arcSeedPairSeedLength,List.length_append,List.length_cons,List.length_replicate]
    change 1+(a+1)+(b+1)+(value.val+1)+(count+1)+(A.length+S.length+rows.length+1) ≤ _
    change _ ≤ a+(b+(A.length+1)+1)+(value.val+count+2+S.length)+(rows.length+1)+1
    omega

private theorem arcSeedPairOutputLength {N : ℕ} (rows : SteinerArcSeedPairRequest N) :
    (encodeSteinerUnaryArcSeedPairedRows rows).length =
      (arcSeedPairArcRows (rows.map Prod.fst)).length+(encodeSteinerSeedIndexUnaryField (rows.map Prod.snd)).length := by
  induction rows with
  | nil => rfl
  | cons row rows ih =>
    obtain ⟨⟨a,b⟩,value,count⟩ := row
    change (arcSeedPairArcRows [(a,b)]++encodeSteinerSeedIndexUnaryField [(value,count)]++
      encodeSteinerUnaryArcSeedPairedRows rows).length = _
    rw [List.length_append,List.length_append,arcSeedPairArcsLength,arcSeedPairSeedLength,ih]
    simp only [List.map_cons,arcSeedPairArcsLength,arcSeedPairSeedLength]
    change a+b+2+0+(value.val+count+2+0)+
      ((arcSeedPairArcRows (rows.map Prod.fst)).length+(encodeSteinerSeedIndexUnaryField (rows.map Prod.snd)).length) = _
    omega

private theorem arcSeedPairRowCount_le {N : ℕ} (rows : SteinerArcSeedPairRequest N) :
    rows.length ≤ (arcSeedPairArcRows (rows.map Prod.fst)).length := by
  induction rows with
  | nil => exact Nat.le_refl 0
  | cons row rows ih =>
    obtain ⟨⟨a,b⟩,record⟩ := row
    simp only [List.map_cons,List.length_cons,arcSeedPairArcsLength]
    omega

private theorem arcSeedPairInit (word : List ArcSeedPairSymbol) :
    initList steinerUnaryArcSeedPairMachine word = arcSeedPairCfg (some .archiveArcs) word [] [] [] := by
  apply congrArg (fun stk : Fin 4 → List ArcSeedPairSymbol =>
    (⟨some .archiveArcs,none,stk⟩ : steinerUnaryArcSeedPairMachine.Cfg))
  funext i
  fin_cases i <;> rfl

private theorem arcSeedPairHalt (word : List ArcSeedPairSymbol) :
    haltList steinerUnaryArcSeedPairMachine word = arcSeedPairCfg none word [] [] [] := by
  apply congrArg (fun stk : Fin 4 → List ArcSeedPairSymbol =>
    (⟨none,none,stk⟩ : steinerUnaryArcSeedPairMachine.Cfg))
  funext i
  fin_cases i <;> rfl

/-- Pair the exact prepared arc and seed rows in linear native time.
The unread suffix starts at the same arc-field boundary. -/
noncomputable def steinerUnaryArcSeedPairMachine_run {N : ℕ} (rows : SteinerArcSeedPairRequest N)
    (tail : List ArcSeedPairSymbol) :
    let input := encodeSteinerUnaryArcSeedPairInput rows tail
    TM2OutputsInTime steinerUnaryArcSeedPairMachine input
      (some (encodeSteinerUnaryArcSeedPairedRows rows++steinerSeedIndexFieldEnd true::tail))
      (5*input.length) := by
  let A := arcSeedPairArcRows (rows.map Prod.fst)
  let S := encodeSteinerSeedIndexUnaryField (rows.map Prod.snd)
  let rest := steinerSeedIndexFieldEnd true::tail
  let out := encodeSteinerUnaryArcSeedPairedRows rows
  have disjoint : arcSeedPairBoundary ∉ A := by
    simp [A,arcSeedPairArcRows,arcSeedPairBoundary,steinerGraphSeedWordSymbol]
  have archive := arcSeedPairReadArcs A (S++rest) [] disjoint
  rw [List.append_nil] at archive
  have feed := arcSeedPairRestoreArcs A.reverse [] (S++rest)
  rw [List.reverse_reverse,List.append_nil,List.length_reverse] at feed
  have pairs := arcSeedPairRows rows tail []
  rw [List.append_nil] at pairs
  have finish := arcSeedPairRestoreResult out.reverse rest
  rw [List.reverse_reverse,List.length_reverse] at finish
  have all := arcSeedPairThen (arcSeedPairThen (arcSeedPairThen archive feed) pairs) finish
  change EvalsToInTime steinerUnaryArcSeedPairMachine.step (initList steinerUnaryArcSeedPairMachine _)
    (some (haltList steinerUnaryArcSeedPairMachine _)) _
  rw [arcSeedPairInit,arcSeedPairHalt]
  refine ⟨all.toEvalsTo,all.steps_le_m.trans ?_⟩
  have outputLength : out.length = A.length+S.length := arcSeedPairOutputLength rows
  have rowsLength : rows.length ≤ A.length := arcSeedPairRowCount_le rows
  simp only [encodeSteinerUnaryArcSeedPairInput,List.length_append,List.length_cons]
  change A.length+1+(A.length+1)+(A.length+S.length+rows.length+1)+(out.length+1) ≤
    5*(A.length+(S.length+(tail.length+1)+1))
  omega

/-- The prepared format admits a linear polynomial in its full encoded size. -/
noncomputable def steinerUnaryArcSeedPairMachine_polytime (N : ℕ) :
    TM2ComputableInPolyTime
      (fun input : SteinerArcSeedPairRequest N × List ArcSeedPairSymbol =>
        encodeSteinerUnaryArcSeedPairInput input.1 input.2)
      id (fun input => encodeSteinerUnaryArcSeedPairedRows input.1++steinerSeedIndexFieldEnd true::input.2) where
  tm := steinerUnaryArcSeedPairMachine
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time := Polynomial.C 5*Polynomial.X
  outputsFun input := by
    simpa only [Equiv.refl,List.map_id_fun,id_eq,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X]
      using steinerUnaryArcSeedPairMachine_run input.1 input.2

/-- Use the same canonical rank for the graph's directed pairs and the
complete decoded seed record list. -/
def steinerUnaryCanonicalArcSeedPairRequest {n : ℕ} (G : Arcs (Fin n))
    (records : Fin G.card → Fin G.card × ℕ) : SteinerArcSeedPairRequest G.card :=
  (steinerCanonicalArcSeedRows G (List.ofFn records)).map fun row => (steinerUnaryArcValues row.1,row.2)

/-- The pairing frame is the actual canonical graph table followed by
the actual unary arc field of a complete canonical seed packet. -/
theorem encodeSteinerUnaryArcSeedPairInput_canonical {n : ℕ} (rows : List (Fin n × Fin n))
    (records : Fin rows.toFinset.card → Fin rows.toFinset.card × ℕ) (tail : List ArcSeedPairSymbol) :
    encodeSteinerUnaryArcSeedPairInput (steinerUnaryCanonicalArcSeedPairRequest rows.toFinset records) tail =
      (steinerUnaryCanonicalArcAnswer rows).map (fun s => Sum.inr (Sum.inr s))++Sum.inl ()::
        (encodeSteinerSeedIndexUnaryField (List.ofFn records)++steinerSeedIndexFieldEnd true::tail) := by
  simp only [encodeSteinerUnaryArcSeedPairInput,steinerUnaryCanonicalArcSeedPairRequest,
    steinerCanonicalArcSeedRows_ofFn,List.map_ofFn,Function.comp_def,steinerUnaryCanonicalArcAnswer_source,
    arcSeedPairArcRows,arcSeedPairBoundary,List.map_map]
  rfl

end OnlineReachabilityPreservers
