import OnlineReachabilityPreservers.SteinerUnaryGraphArcScoreMachine

/-! Score the original directed arc rows in their supplied order. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev ArcScoresSymbol := SteinerGraphSeedStartSymbol
private abbrev ArcScoresChild := steinerUnaryGraphArcScoreMachine
private instance : Fintype ArcScoresChild.Λ := ArcScoresChild.ΛFin
private instance : Fintype ArcScoresChild.σ := ArcScoresChild.σFin

private inductive ArcScoresScan where
  | target | dimension | source | destination
  deriving DecidableEq

private instance : Fintype ArcScoresScan where
  elems := {.target,.dimension,.source,.destination}
  complete := by intro part; cases part <;> simp

private inductive ArcScoresMove where
  | saveGraph | restoreRows
  | sendGraph | rebuildGraph | sendArc | sendTarget | rebuildTarget
  | saveRecord | clearGraph | clearTarget | output
  deriving DecidableEq

private instance : Fintype ArcScoresMove where
  elems := {.saveGraph,.restoreRows,.sendGraph,.rebuildGraph,.sendArc,.sendTarget,.rebuildTarget,
    .saveRecord,.clearGraph,.clearTarget,.output}
  complete := by intro part; cases part <;> simp

private inductive ArcScoresLabel where
  | scan (part : ArcScoresScan)
  | move (part : ArcScoresMove)
  | choose
  | score (label : ArcScoresChild.Λ)
  deriving Fintype

private inductive ArcScoresPort where
  | live | answer | target | graph | cursor | spare | arc | output
  deriving DecidableEq

private def arcScoresSlot : ArcScoresPort → Fin 28
  | .live => 5
  | .answer => 3
  | .target => 22
  | .graph => 23
  | .cursor => 24
  | .spare => 25
  | .arc => 26
  | .output => 27

private abbrev ArcScoresRegister := Option ArcScoresSymbol × ArcScoresChild.σ
private abbrev ArcScoresCode := StackMachineTag.Program (Fin 28) ArcScoresSymbol ArcScoresLabel ArcScoresRegister

private def arcScoresInitial : ArcScoresRegister := (none,ArcScoresChild.initialState)
private def arcScoresTally : ArcScoresSymbol := steinerGraphSeedWordSymbol (some true)
private def arcScoresFieldEnd : ArcScoresSymbol := steinerGraphSeedWordSymbol none
private def arcScoresGraphSymbol (s : SteinerUnaryCappedRowsSymbol) : ArcScoresSymbol := Sum.inr (Sum.inr s)
private abbrev arcScoresTallies (amount : ℕ) := List.replicate amount arcScoresTally

private def arcScoresNext (label : ArcScoresLabel) : ArcScoresCode :=
  load (fun _ => arcScoresInitial) (goto fun _ => label)
private def arcScoresStop : ArcScoresCode := load (fun _ => arcScoresInitial) halt
private def arcScoresPop (port : ArcScoresPort) (rest : ArcScoresCode) : ArcScoresCode :=
  pop (arcScoresSlot port) (fun _ seen => (seen,ArcScoresChild.initialState)) rest

private def arcScoresKeep (ports : List ArcScoresPort) (rest : ArcScoresCode) : ArcScoresCode :=
  ports.foldr (fun port code => push (arcScoresSlot port) (fun r => r.1.getD arcScoresFieldEnd) code) rest

private def arcScoresScanFrom : ArcScoresScan → ArcScoresPort
  | .target => .live
  | _ => .cursor

private def arcScoresScanTo : ArcScoresScan → List ArcScoresPort
  | .target => [.target]
  | .dimension => []
  | .source | .destination => [.arc]

private def arcScoresScanAfter : ArcScoresScan → ArcScoresLabel
  | .target => .move .saveGraph
  | .dimension => .choose
  | .source => .scan .destination
  | .destination => .move .sendGraph

private def arcScoresMoveFrom : ArcScoresMove → ArcScoresPort
  | .saveGraph => .live
  | .restoreRows | .rebuildGraph | .rebuildTarget => .spare
  | .sendGraph | .clearGraph => .graph
  | .sendArc => .arc
  | .sendTarget | .clearTarget => .target
  | .saveRecord => .answer
  | .output => .output

private def arcScoresMoveTo : ArcScoresMove → List ArcScoresPort
  | .saveGraph => [.graph,.spare]
  | .restoreRows => [.cursor]
  | .sendGraph | .sendTarget => [.live,.spare]
  | .rebuildGraph => [.graph]
  | .sendArc => [.live]
  | .rebuildTarget => [.target]
  | .saveRecord => [.output]
  | .clearGraph | .clearTarget => []
  | .output => [.answer]

private def arcScoresStart : ArcScoresLabel := .score ArcScoresChild.main

private def arcScoresMoveAfter : ArcScoresMove → Option ArcScoresLabel
  | .saveGraph => some (.move .restoreRows)
  | .restoreRows => some (.scan .dimension)
  | .sendGraph => some (.move .rebuildGraph)
  | .rebuildGraph => some (.move .sendArc)
  | .sendArc => some (.move .sendTarget)
  | .sendTarget => some (.move .rebuildTarget)
  | .rebuildTarget => some arcScoresStart
  | .saveRecord => some .choose
  | .clearGraph => some (.move .clearTarget)
  | .clearTarget => some (.move .output)
  | .output => none

private def arcScoresAdvance : Option ArcScoresLabel → ArcScoresCode
  | none => arcScoresStop
  | some label => arcScoresNext label

private def arcScoresTag :
    StackMachineTag ArcScoresSymbol ArcScoresSymbol ArcScoresChild.Λ ArcScoresLabel ArcScoresChild.σ ArcScoresRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister r := (none,r)
  readRegister := Prod.snd
  writeLabel := .score
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def arcScoresSlots : Fin 22 ↪ Fin 28 where
  toFun i := ⟨i.val,i.isLt.trans (by decide)⟩
  inj' := fun _ _ same => Fin.ext (congrArg (Fin.val : Fin 28 → ℕ) same)

private def arcScoresChildCode : ArcScoresLabel → StackMachineTag.Program (Fin 22) ArcScoresSymbol
    ArcScoresLabel ArcScoresRegister
  | .score label => arcScoresTag.returningStatement (.move .saveRecord) (ArcScoresChild.m label)
  | _ => halt

private def arcScoresProgram : ArcScoresLabel → ArcScoresCode
  | .scan part => arcScoresPop (arcScoresScanFrom part) <| arcScoresKeep (arcScoresScanTo part) <|
      branch (fun r => decide (r.1 = some arcScoresFieldEnd))
        (arcScoresNext (arcScoresScanAfter part)) (arcScoresNext (.scan part))
  | .move part => arcScoresPop (arcScoresMoveFrom part) <|
      branch (fun r => r.1.isSome)
        (arcScoresKeep (arcScoresMoveTo part) (arcScoresNext (.move part)))
        (arcScoresAdvance (arcScoresMoveAfter part))
  | .choose => peek (arcScoresSlot .cursor) (fun _ seen => (seen,ArcScoresChild.initialState)) <|
      branch (fun r => r.1.isSome) (arcScoresNext (.scan .source)) (arcScoresNext (.move .clearGraph))
  | .score label => StackIndexEmbedding.statement arcScoresSlots (arcScoresChildCode (.score label))

/-- Score the graph's raw arc rows while a separate cursor retains
their original order. The graph and target archives supply each query. -/
abbrev steinerUnaryGraphArcScoresMachine : FinTM2 where
  K := Fin 28
  k₀ := 5
  k₁ := 3
  Γ _ := ArcScoresSymbol
  Λ := ArcScoresLabel
  main := .scan .target
  σ := ArcScoresRegister
  initialState := arcScoresInitial
  m := arcScoresProgram

@[ext]
private structure ArcScoresWords where
  live : List ArcScoresSymbol := []
  answer : List ArcScoresSymbol := []
  target : List ArcScoresSymbol := []
  graph : List ArcScoresSymbol := []
  cursor : List ArcScoresSymbol := []
  spare : List ArcScoresSymbol := []
  arc : List ArcScoresSymbol := []
  output : List ArcScoresSymbol := []

private def arcScoresGet (words : ArcScoresWords) : ArcScoresPort → List ArcScoresSymbol
  | .live => words.live
  | .answer => words.answer
  | .target => words.target
  | .graph => words.graph
  | .cursor => words.cursor
  | .spare => words.spare
  | .arc => words.arc
  | .output => words.output

private def arcScoresPut (words : ArcScoresWords) (port : ArcScoresPort) (data : List ArcScoresSymbol) : ArcScoresWords :=
  match port with
  | .live => {words with live := data}
  | .answer => {words with answer := data}
  | .target => {words with target := data}
  | .graph => {words with graph := data}
  | .cursor => {words with cursor := data}
  | .spare => {words with spare := data}
  | .arc => {words with arc := data}
  | .output => {words with output := data}

private def arcScoresTapes (words : ArcScoresWords) (i : Fin 28) : List ArcScoresSymbol :=
  if i = 5 then words.live else if i = 3 then words.answer else if i = 22 then words.target
  else if i = 23 then words.graph else if i = 24 then words.cursor else if i = 25 then words.spare
  else if i = 26 then words.arc else if i = 27 then words.output else []

private def arcScoresCfg (label : Option ArcScoresLabel) (words : ArcScoresWords) :
    steinerUnaryGraphArcScoresMachine.Cfg :=
  ⟨label,arcScoresInitial,arcScoresTapes words⟩

private abbrev ArcScoresRun (a b : steinerUnaryGraphArcScoresMachine.Cfg) (time : ℕ) :=
  EvalsToInTime steinerUnaryGraphArcScoresMachine.step a (some b) time

private def arcScoresOne {a b : steinerUnaryGraphArcScoresMachine.Cfg}
    (move : steinerUnaryGraphArcScoresMachine.step a = some b) : ArcScoresRun a b 1 := ⟨⟨1,move⟩,le_rfl⟩

private def arcScoresThen {a b c : steinerUnaryGraphArcScoresMachine.Cfg} {x y : ℕ}
    (first : ArcScoresRun a b x) (second : ArcScoresRun b c y) : ArcScoresRun a c (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ first second

private def arcScoresField (value : ℕ) : List ArcScoresSymbol := arcScoresTallies value++[arcScoresFieldEnd]

/-- A typed target followed by the original framed graph. -/
def encodeSteinerUnaryGraphArcScores {n : ℕ} (rows : List (Fin n × Fin n)) (target : Fin n) :
    List ArcScoresSymbol :=
  arcScoresField target.val++(encodeSteinerUnaryGraphHopCodes rows).map arcScoresGraphSymbol

/-- Every original row receives an exact destination hop count. -/
def steinerUnaryGraphArcScoresAnswer {n : ℕ} (rows : List (Fin n × Fin n)) (target : Fin n) :
    List ArcScoresSymbol :=
  encodeSteinerUnaryArcSeedPairedRows (steinerUnaryDecreasingArcRows rows.toFinset rows target)

private theorem arcScoresRead (words : ArcScoresWords) (port : ArcScoresPort) :
    arcScoresTapes words (arcScoresSlot port) = arcScoresGet words port := by
  cases port <;> rfl

private theorem arcScoresWrite (words : ArcScoresWords) (port : ArcScoresPort) (data : List ArcScoresSymbol) :
    Function.update (arcScoresTapes words) (arcScoresSlot port) data =
      arcScoresTapes (arcScoresPut words port data) := by
  cases port <;> funext i <;> fin_cases i <;> rfl

private theorem arcScoresGetPut (words : ArcScoresWords) (port read : ArcScoresPort) (data : List ArcScoresSymbol) :
    arcScoresGet (arcScoresPut words port data) read = if read = port then data else arcScoresGet words read := by
  cases port <;> cases read <;> rfl

private theorem arcScoresPutPut (words : ArcScoresWords) (port : ArcScoresPort)
    (first second : List ArcScoresSymbol) :
    arcScoresPut (arcScoresPut words port first) port second = arcScoresPut words port second := by
  cases port <;> rfl

private theorem arcScoresWordsEq {a b : ArcScoresWords} (equal : ∀ port, arcScoresGet a port = arcScoresGet b port) :
    a = b :=
  ArcScoresWords.ext (equal .live) (equal .answer) (equal .target) (equal .graph)
    (equal .cursor) (equal .spare) (equal .arc) (equal .output)

private def arcScoresPrepend (ports : List ArcScoresPort) (data : List ArcScoresSymbol)
    (words : ArcScoresWords) : ArcScoresWords :=
  ports.foldl (fun ws port => arcScoresPut ws port (data++arcScoresGet ws port)) words

private theorem arcScoresPrependRead (ports : List ArcScoresPort) (unique : ports.Nodup)
    (data : List ArcScoresSymbol) (words : ArcScoresWords) (port : ArcScoresPort) :
    arcScoresGet (arcScoresPrepend ports data words) port =
      if port ∈ ports then data++arcScoresGet words port else arcScoresGet words port := by
  induction ports generalizing words with
  | nil => simp [arcScoresPrepend]
  | cons first rest ih =>
    let next := arcScoresPut words first (data++arcScoresGet words first)
    have separate := List.nodup_cons.mp unique
    change arcScoresGet (arcScoresPrepend rest data next) port =
      if port ∈ first::rest then data++arcScoresGet words port else arcScoresGet words port
    rw [ih separate.2,arcScoresGetPut]
    by_cases same : port = first
    · subst port; simp [separate.1]
    · simp [same,List.mem_cons]

private theorem arcScoresPrependEmpty (ports : List ArcScoresPort) (unique : ports.Nodup) (words : ArcScoresWords) :
    arcScoresPrepend ports [] words = words := by
  apply arcScoresWordsEq
  intro port
  simp only [arcScoresPrependRead ports unique,List.nil_append,ite_self]

private theorem arcScoresPrependAppend (ports : List ArcScoresPort) (unique : ports.Nodup)
    (first second : List ArcScoresSymbol) (words : ArcScoresWords) :
    arcScoresPrepend ports first (arcScoresPrepend ports second words) = arcScoresPrepend ports (first++second) words := by
  apply arcScoresWordsEq
  intro port
  by_cases present : port ∈ ports <;> simp [arcScoresPrependRead ports unique,present,List.append_assoc]

private theorem arcScoresPrependWrite (ports : List ArcScoresPort) (unique : ports.Nodup)
    (part : ArcScoresPort) (apart : part ∉ ports) (prefixWord data : List ArcScoresSymbol) (words : ArcScoresWords) :
    arcScoresPrepend ports prefixWord (arcScoresPut words part data) =
      arcScoresPut (arcScoresPrepend ports prefixWord words) part data := by
  apply arcScoresWordsEq
  intro port
  by_cases same : port = part
  · subst port
    simp [arcScoresPrependRead ports unique,arcScoresGetPut,apart]
  · simp [arcScoresPrependRead ports unique,arcScoresGetPut,same]

private theorem arcScoresKeepStepAux (ports : List ArcScoresPort) (symbol : ArcScoresSymbol)
    (rest : ArcScoresCode) (words : ArcScoresWords) :
    TM2.stepAux (arcScoresKeep ports rest) (some symbol,ArcScoresChild.initialState) (arcScoresTapes words) =
      TM2.stepAux rest (some symbol,ArcScoresChild.initialState) (arcScoresTapes (arcScoresPrepend ports [symbol] words)) := by
  induction ports generalizing words with
  | nil => rfl
  | cons port ports ih =>
    change TM2.stepAux (arcScoresKeep ports rest) (some symbol,ArcScoresChild.initialState)
      (Function.update (arcScoresTapes words) (arcScoresSlot port)
        (symbol::arcScoresTapes words (arcScoresSlot port))) = _
    rw [arcScoresRead,arcScoresWrite]
    exact ih _

private theorem arcScoresMoveUnique (part : ArcScoresMove) : (arcScoresMoveTo part).Nodup := by
  cases part <;> simp [arcScoresMoveTo]

private theorem arcScoresMoveApart (part : ArcScoresMove) : arcScoresMoveFrom part ∉ arcScoresMoveTo part := by
  cases part <;> simp [arcScoresMoveFrom,arcScoresMoveTo]

private theorem arcScoresScanUnique (part : ArcScoresScan) : (arcScoresScanTo part).Nodup := by
  cases part <;> simp [arcScoresScanTo]

private theorem arcScoresScanApart (part : ArcScoresScan) : arcScoresScanFrom part ∉ arcScoresScanTo part := by
  cases part <;> simp [arcScoresScanFrom,arcScoresScanTo]

private theorem arcScoresMoveOne (part : ArcScoresMove) (symbol : ArcScoresSymbol) (tail : List ArcScoresSymbol)
    (words : ArcScoresWords) :
    steinerUnaryGraphArcScoresMachine.step
      (arcScoresCfg (some (.move part)) (arcScoresPut words (arcScoresMoveFrom part) (symbol::tail))) =
      some (arcScoresCfg (some (.move part))
        (arcScoresPut (arcScoresPrepend (arcScoresMoveTo part) [symbol] words) (arcScoresMoveFrom part) tail)) := by
  let sourcePort := arcScoresMoveFrom part
  let state := arcScoresPut words sourcePort (symbol::tail)
  change some (TM2.stepAux (arcScoresProgram (.move part)) arcScoresInitial (arcScoresTapes state)) = _
  simp only [arcScoresProgram,arcScoresPop,TM2.stepAux,arcScoresRead,arcScoresGetPut,ite_true,state,sourcePort,
    List.head?_cons,List.tail_cons,Option.isSome_some,Bool.cond_true,arcScoresWrite,arcScoresPutPut]
  rw [arcScoresKeepStepAux,arcScoresPrependWrite _ (arcScoresMoveUnique part) _ (arcScoresMoveApart part)]
  rfl

private theorem arcScoresMoveLast (part : ArcScoresMove) (words : ArcScoresWords) :
    steinerUnaryGraphArcScoresMachine.step (arcScoresCfg (some (.move part)) (arcScoresPut words (arcScoresMoveFrom part) [])) =
      some (arcScoresCfg (arcScoresMoveAfter part) (arcScoresPut words (arcScoresMoveFrom part) [])) := by
  change some (TM2.stepAux (arcScoresProgram (.move part)) arcScoresInitial
    (arcScoresTapes (arcScoresPut words (arcScoresMoveFrom part) []))) = _
  simp only [arcScoresProgram,arcScoresPop,TM2.stepAux,arcScoresRead,arcScoresGetPut,ite_true,
    List.head?_nil,List.tail_nil,Option.isSome_none,Bool.cond_false,arcScoresWrite,arcScoresPutPut]
  cases part <;> rfl

private def arcScoresMove (part : ArcScoresMove) (source : List ArcScoresSymbol) (words : ArcScoresWords) :
    ArcScoresRun (arcScoresCfg (some (.move part)) (arcScoresPut words (arcScoresMoveFrom part) source))
      (arcScoresCfg (arcScoresMoveAfter part) (arcScoresPut
        (arcScoresPrepend (arcScoresMoveTo part) source.reverse words) (arcScoresMoveFrom part) [])) (source.length+1) := by
  induction source generalizing words with
  | nil =>
    rw [List.reverse_nil,arcScoresPrependEmpty _ (arcScoresMoveUnique part)]
    exact arcScoresOne (arcScoresMoveLast part words)
  | cons symbol source ih =>
    have first := arcScoresOne (arcScoresMoveOne part symbol source words)
    have all := arcScoresThen first (ih (arcScoresPrepend (arcScoresMoveTo part) [symbol] words))
    rw [arcScoresPrependAppend _ (arcScoresMoveUnique part)] at all
    simpa only [List.reverse_cons,List.length_cons,Nat.add_comm] using all

private def arcScoresScanSymbol (last : Bool) : ArcScoresSymbol := if last then arcScoresFieldEnd else arcScoresTally

private theorem arcScoresScanOne (part : ArcScoresScan) (last : Bool) (tail : List ArcScoresSymbol)
    (words : ArcScoresWords) :
    let symbol := arcScoresScanSymbol last
    steinerUnaryGraphArcScoresMachine.step
      (arcScoresCfg (some (.scan part)) (arcScoresPut words (arcScoresScanFrom part) (symbol::tail))) =
      some (arcScoresCfg (some (if last then arcScoresScanAfter part else .scan part))
        (arcScoresPut (arcScoresPrepend (arcScoresScanTo part) [symbol] words) (arcScoresScanFrom part) tail)) := by
  let symbol := arcScoresScanSymbol last
  have equal : decide (some symbol = some arcScoresFieldEnd) = last := by cases last <;> rfl
  change some (TM2.stepAux (arcScoresProgram (.scan part)) arcScoresInitial
    (arcScoresTapes (arcScoresPut words (arcScoresScanFrom part) (symbol::tail)))) = _
  simp only [arcScoresProgram,arcScoresPop,TM2.stepAux,arcScoresRead,arcScoresGetPut,ite_true,
    List.head?_cons,List.tail_cons,arcScoresWrite,arcScoresPutPut]
  rw [arcScoresKeepStepAux,arcScoresPrependWrite _ (arcScoresScanUnique part) _ (arcScoresScanApart part)]
  simp only [TM2.stepAux,equal,arcScoresNext,arcScoresCfg]
  cases last <;> rfl

private def arcScoresScan (part : ArcScoresScan) (amount : ℕ) (tail : List ArcScoresSymbol) (words : ArcScoresWords) :
    ArcScoresRun (arcScoresCfg (some (.scan part))
        (arcScoresPut words (arcScoresScanFrom part) (arcScoresTallies amount++arcScoresFieldEnd::tail)))
      (arcScoresCfg (some (arcScoresScanAfter part))
        (arcScoresPut (arcScoresPrepend (arcScoresScanTo part) (arcScoresFieldEnd::arcScoresTallies amount) words)
          (arcScoresScanFrom part) tail)) (amount+1) := by
  induction amount generalizing words with
  | zero => exact arcScoresOne (arcScoresScanOne part true tail words)
  | succ amount ih =>
    let rest := arcScoresTallies amount++arcScoresFieldEnd::tail
    have first := arcScoresOne (arcScoresScanOne part false rest words)
    have all := arcScoresThen first (ih (arcScoresPrepend (arcScoresScanTo part) [arcScoresTally] words))
    rw [arcScoresPrependAppend _ (arcScoresScanUnique part)] at all
    have counts : (arcScoresFieldEnd::arcScoresTallies amount)++[arcScoresTally] =
        arcScoresFieldEnd::arcScoresTallies (amount+1) := by
      simp only [List.cons_append,arcScoresTallies,List.replicate_succ']
    rw [counts] at all
    simpa [arcScoresScanSymbol,List.replicate_succ,List.cons_append,Nat.add_comm] using all

private theorem arcScoresChooseOne (symbol : ArcScoresSymbol) (tail : List ArcScoresSymbol) (words : ArcScoresWords) :
    steinerUnaryGraphArcScoresMachine.step (arcScoresCfg (some .choose) {words with cursor := symbol::tail}) =
      some (arcScoresCfg (some (.scan .source)) {words with cursor := symbol::tail}) := rfl

private theorem arcScoresChooseEmpty (words : ArcScoresWords) :
    steinerUnaryGraphArcScoresMachine.step (arcScoresCfg (some .choose) {words with cursor := []}) =
      some (arcScoresCfg (some (.move .clearGraph)) {words with cursor := []}) := rfl

private def arcScoresPassive (words : ArcScoresWords) : ArcScoresWords := {words with live := [], answer := []}

private noncomputable def arcScoresMounted (words : ArcScoresWords) (c : ArcScoresChild.Cfg) :
    steinerUnaryGraphArcScoresMachine.Cfg :=
  StackIndexEmbedding.configuration arcScoresSlots (arcScoresTapes (arcScoresPassive words))
    (arcScoresTag.returningConfiguration (.move .saveRecord) c)

private theorem arcScoresMountedStep (words : ArcScoresWords) {a b : ArcScoresChild.Cfg}
    (move : ArcScoresChild.step a = some b) :
    steinerUnaryGraphArcScoresMachine.step (arcScoresMounted words a) = some (arcScoresMounted words b) := by
  have tagged := arcScoresTag.step_embedded_return (.move .saveRecord) (base := ArcScoresChild.m)
    (host := arcScoresChildCode) (fun _ => rfl) move
  have embedded := StackIndexEmbedding.step_on arcScoresSlots (base := arcScoresChildCode)
    (arcScoresTapes (arcScoresPassive words)) (arcScoresTag.returningConfiguration (.move .saveRecord) a)
  rw [tagged] at embedded
  rcases a with ⟨label,r,tapes⟩
  cases label with
  | none => contradiction
  | some _ => exact embedded

private theorem arcScoresMountedTapes (port : Fin 22) (word : List ArcScoresSymbol) (words : ArcScoresWords)
    (active : Fin 22 → List ArcScoresSymbol) (shape : ∀ i, active i = if i = port then word else []) :
    let passive := arcScoresTapes (arcScoresPassive words)
    StackIndexEmbedding.tapesAt arcScoresSlots active passive =
      Function.update passive (arcScoresSlots port) word := by
  dsimp only
  funext i
  by_cases activePort : ∃ j, arcScoresSlots j = i
  · obtain ⟨j,rfl⟩ := activePort
    rw [StackIndexEmbedding.tapesAt_image,shape]
    by_cases equal : j = port
    · subst j; simp
    · have apart (k : ℕ) (large : 22 ≤ k) (inRange : k < 28) :
        arcScoresSlots j ≠ (⟨k,inRange⟩ : Fin 28) := by
        intro same
        have number : j.val = k := congrArg Fin.val same
        omega
      rw [Function.update_of_ne (arcScoresSlots.injective.ne equal),ite_eq_right equal]
      have beyond22 : arcScoresSlots j ≠ 22 := apart 22 (by decide) (by decide)
      have beyond23 : arcScoresSlots j ≠ 23 := apart 23 (by decide) (by decide)
      have beyond24 : arcScoresSlots j ≠ 24 := apart 24 (by decide) (by decide)
      have beyond25 : arcScoresSlots j ≠ 25 := apart 25 (by decide) (by decide)
      have beyond26 : arcScoresSlots j ≠ 26 := apart 26 (by decide) (by decide)
      have beyond27 : arcScoresSlots j ≠ 27 := apart 27 (by decide) (by decide)
      simp [arcScoresPassive,arcScoresTapes,beyond22,beyond23,beyond24,beyond25,beyond26,beyond27]
  · have outside : ∀ j, arcScoresSlots j ≠ i := fun j eq => activePort ⟨j,eq⟩
    rw [StackIndexEmbedding.tapesAt_extra _ _ _ outside,Function.update_of_ne (outside port).symm]

private theorem arcScoresMountedInit (words : ArcScoresWords) (word : List ArcScoresSymbol) :
    arcScoresMounted words (initList ArcScoresChild word) =
      arcScoresCfg (some arcScoresStart) {arcScoresPassive words with live := word} := by
  apply congrArg (fun stk : Fin 28 → List ArcScoresSymbol =>
    (⟨some arcScoresStart,arcScoresInitial,stk⟩ : steinerUnaryGraphArcScoresMachine.Cfg))
  refine (arcScoresMountedTapes 5 word words _ ?_).trans (arcScoresWrite (arcScoresPassive words) .live word)
  intro i
  change ((initList ArcScoresChild word).stk i).map id = _
  rw [List.map_id]
  rfl

private theorem arcScoresMountedHalt (words : ArcScoresWords) (word : List ArcScoresSymbol) :
    arcScoresMounted words (haltList ArcScoresChild word) =
      arcScoresCfg (some (.move .saveRecord)) {arcScoresPassive words with answer := word} := by
  apply congrArg (fun stk : Fin 28 → List ArcScoresSymbol =>
    (⟨some (.move .saveRecord),arcScoresInitial,stk⟩ : steinerUnaryGraphArcScoresMachine.Cfg))
  refine (arcScoresMountedTapes 3 word words _ ?_).trans (arcScoresWrite (arcScoresPassive words) .answer word)
  intro i
  change ((haltList ArcScoresChild word).stk i).map id = _
  rw [List.map_id]
  rfl

private noncomputable def arcScoresChildRun (words : ArcScoresWords)
    {input output : List ArcScoresSymbol} {time : ℕ}
    (run : TM2OutputsInTime ArcScoresChild input (some output) time) :
    ArcScoresRun (arcScoresCfg (some arcScoresStart) {arcScoresPassive words with live := input})
      (arcScoresCfg (some (.move .saveRecord)) {arcScoresPassive words with answer := output}) time := by
  have trace := iterate_map_some (base := ArcScoresChild.step) (arcScoresMounted words)
    (fun move => arcScoresMountedStep words move) run.steps run.evals_in_steps
  change _ = some (arcScoresMounted words (haltList ArcScoresChild output)) at trace
  rw [arcScoresMountedInit,arcScoresMountedHalt] at trace
  exact ⟨⟨run.steps,trace⟩,run.steps_le_m⟩

private theorem arcScoresFieldPrepend (n : ℕ) (tail : List ArcScoresSymbol) :
    arcScoresTallies n++arcScoresFieldEnd::tail = arcScoresField n++tail := by
  simp only [arcScoresField,List.append_assoc,List.singleton_append]

private theorem arcScoresFieldReverse (n : ℕ) :
    (arcScoresField n).reverse = arcScoresFieldEnd::arcScoresTallies n := by
  simp only [arcScoresField,arcScoresTallies,List.reverse_append,List.reverse_singleton,List.reverse_replicate,
    List.singleton_append]

private theorem arcScoresFieldLength (n : ℕ) : (arcScoresField n).length = n+1 := by
  simp only [arcScoresField,List.length_append,List.length_replicate,List.length_singleton]

private def arcScoresRowsWord {n : ℕ} (rows : List (Fin n × Fin n)) : List ArcScoresSymbol :=
  (encodeSteinerUnaryArcRows (rows.map steinerUnaryArcValues)).map steinerGraphSeedWordSymbol

private theorem arcScoresRowsCons {n : ℕ} (row : Fin n × Fin n) (rows : List (Fin n × Fin n)) :
    arcScoresRowsWord (row::rows) =
      arcScoresField row.1.val++(arcScoresField row.2.val++arcScoresRowsWord rows) := by
  obtain ⟨u,v⟩ := row
  simp only [arcScoresRowsWord,List.map_cons,steinerUnaryArcValues,encodeSteinerUnaryArcRows_cons,List.map_append,List.map_replicate,
    arcScoresField,List.append_assoc,List.singleton_append]
  rfl

private def arcScoresGraphWord {n : ℕ} (rows : List (Fin n × Fin n)) : List ArcScoresSymbol :=
  (encodeSteinerUnaryGraphHopCodes rows).map arcScoresGraphSymbol

private theorem arcScoresGraphFields {n : ℕ} (rows : List (Fin n × Fin n)) :
    arcScoresGraphWord rows = arcScoresField n++arcScoresRowsWord rows := by
  simp only [arcScoresGraphWord,encodeSteinerUnaryGraphHopCodes,encodeSteinerUnaryGraphQueryFrame,
    encodeSteinerUnaryArcEnumerationInput,List.map_append,List.map_replicate,List.map_map,List.map_cons,
    arcScoresField,arcScoresRowsWord,List.append_assoc,List.singleton_append]
  rfl

private theorem arcScoresChildFrame {n : ℕ} (rows : List (Fin n × Fin n)) (row : Fin n × Fin n) (target : Fin n) :
    encodeSteinerUnaryGraphArcScore rows row target =
      arcScoresField target.val++(arcScoresField row.1.val++(arcScoresField row.2.val++arcScoresGraphWord rows)) := by
  simp only [encodeSteinerUnaryGraphArcScore,encodeSteinerUnaryRoundPriorVector,List.flatMap_cons,List.flatMap_nil,
    List.map_append,List.map_replicate,List.map_singleton,List.append_nil,List.append_assoc,arcScoresField,arcScoresGraphWord]
  rfl

private theorem arcScoresInit (word : List ArcScoresSymbol) :
    initList steinerUnaryGraphArcScoresMachine word = arcScoresCfg (some (.scan .target)) {live := word} := by
  apply congrArg (fun stk : Fin 28 → List ArcScoresSymbol =>
    (⟨some (.scan .target),arcScoresInitial,stk⟩ : steinerUnaryGraphArcScoresMachine.Cfg))
  funext i
  simp [steinerUnaryGraphArcScoresMachine,arcScoresTapes]

private theorem arcScoresHalt (word : List ArcScoresSymbol) :
    haltList steinerUnaryGraphArcScoresMachine word = arcScoresCfg none {answer := word} := by
  apply congrArg (fun stk : Fin 28 → List ArcScoresSymbol =>
    (⟨none,arcScoresInitial,stk⟩ : steinerUnaryGraphArcScoresMachine.Cfg))
  funext i
  by_cases same : i = 3
  · subst i; rfl
  · simp [steinerUnaryGraphArcScoresMachine,arcScoresTapes,same]

private def arcScoresWithin {a b : steinerUnaryGraphArcScoresMachine.Cfg} {x y : ℕ}
    (run : ArcScoresRun a b x) (fits : x ≤ y) : ArcScoresRun a b y :=
  ⟨run.toEvalsTo,run.steps_le_m.trans fits⟩

private def arcScoresReady (target graph cursor output : List ArcScoresSymbol) : ArcScoresWords :=
  {target := target.reverse,graph := graph.reverse,cursor := cursor,output := output}

private def arcScoresStartScan {n : ℕ} (rows : List (Fin n × Fin n)) (target : Fin n) :
    let key := arcScoresField target.val
    let graph := arcScoresGraphWord rows
    ArcScoresRun (initList steinerUnaryGraphArcScoresMachine (encodeSteinerUnaryGraphArcScores rows target))
      (arcScoresCfg (some .choose) (arcScoresReady key graph (arcScoresRowsWord rows) []))
      (key.length+2*graph.length+n+3) := by
  let K := arcScoresField target.val
  let G := arcScoresGraphWord rows
  let c := arcScoresRowsWord rows
  have read := arcScoresScan .target target.val G {}
  have retain := arcScoresMove .saveGraph G {target := K.reverse}
  have cursor := arcScoresMove .restoreRows G.reverse {target := K.reverse,graph := G.reverse}
  have skip := arcScoresScan .dimension n c {target := K.reverse,graph := G.reverse}
  simp only [arcScoresScanFrom,arcScoresScanTo,arcScoresScanAfter,arcScoresMoveFrom,arcScoresMoveTo,arcScoresMoveAfter,
    arcScoresPrepend,List.foldl_cons,List.foldl_nil,arcScoresPut,arcScoresGet,arcScoresFieldPrepend,← arcScoresFieldReverse,
    List.append_nil,List.reverse_reverse,List.length_reverse] at read retain cursor skip
  have graphShape : arcScoresCfg (some (.scan .dimension)) {target := K.reverse,graph := G.reverse,cursor := G} =
      arcScoresCfg (some (.scan .dimension)) {target := K.reverse,graph := G.reverse,cursor := arcScoresField n++c} :=
    congrArg (fun word => arcScoresCfg (some (.scan .dimension)) {target := K.reverse,graph := G.reverse,cursor := word})
      (arcScoresGraphFields rows)
  rw [graphShape] at cursor
  have all := arcScoresThen (arcScoresThen (arcScoresThen read retain) cursor) skip
  change ArcScoresRun (initList steinerUnaryGraphArcScoresMachine (K++G))
    (arcScoresCfg (some .choose) (arcScoresReady K G c [])) _
  rw [arcScoresInit]
  apply arcScoresWithin all
  change _ ≤ K.length+2*G.length+n+3
  rw [arcScoresFieldLength]
  omega

private theorem arcScoresChooseField (u : ℕ) (tail : List ArcScoresSymbol) (words : ArcScoresWords) :
    steinerUnaryGraphArcScoresMachine.step (arcScoresCfg (some .choose) {words with cursor := arcScoresField u++tail}) =
      some (arcScoresCfg (some (.scan .source)) {words with cursor := arcScoresField u++tail}) := by
  rw [← arcScoresFieldPrepend]
  cases u <;> rfl

private noncomputable def arcScoresOneRecord {n : ℕ} (rows : List (Fin n × Fin n)) (target : Fin n)
    (row : Fin n × Fin n) (cursor output : List ArcScoresSymbol) :
    let K := arcScoresField target.val
    let G := arcScoresGraphWord rows
    let arc := arcScoresField row.1.val++arcScoresField row.2.val
    let score := steinerUnaryGraphArcScoreAnswer rows row target
    let T := steinerUnaryGraphArcScoreTime (encodeSteinerUnaryGraphArcScore rows row target).length
    ArcScoresRun (arcScoresCfg (some .choose) (arcScoresReady K G (arc++cursor) output))
      (arcScoresCfg (some .choose) (arcScoresReady K G cursor (score.reverse++output)))
      (T+2*arc.length+2*(K.length+G.length)+score.length+7) := by
  let K := arcScoresField target.val
  let G := arcScoresGraphWord rows
  let U := arcScoresField row.1.val
  let V := arcScoresField row.2.val
  let arc := U++V
  let rowStore := V.reverse++U.reverse
  let score := steinerUnaryGraphArcScoreAnswer rows row target
  let words := arcScoresReady K G cursor output
  let t := steinerUnaryGraphArcScoreTime (encodeSteinerUnaryGraphArcScore rows row target).length
  have choose := arcScoresOne (arcScoresChooseField row.1.val (V++cursor) words)
  have readSource := arcScoresScan .source row.1.val (V++cursor) words
  have readDestination := arcScoresScan .destination row.2.val cursor {words with arc := U.reverse}
  have sendGraph := arcScoresMove .sendGraph G.reverse {words with arc := rowStore}
  have restoreGraph := arcScoresMove .rebuildGraph G {words with graph := [],live := G,arc := rowStore}
  have sendRow := arcScoresMove .sendArc rowStore {words with live := G}
  have sendTarget := arcScoresMove .sendTarget K.reverse {words with live := arc++G}
  have restoreTarget := arcScoresMove .rebuildTarget K {words with target := [],live := K++(arc++G)}
  have child := arcScoresChildRun words (steinerUnaryGraphArcScoreMachine_run rows row target)
  have save := arcScoresMove .saveRecord score words
  have reverseRow : rowStore.reverse = arc := by simp only [rowStore,List.reverse_append,List.reverse_reverse,arc]
  have storedLength : rowStore.length = arc.length := by rw [← reverseRow,List.length_reverse]
  simp only [arcScoresScanFrom,arcScoresScanTo,arcScoresScanAfter,
    arcScoresMoveFrom,arcScoresMoveTo,arcScoresMoveAfter,arcScoresPrepend,List.foldl_cons,List.foldl_nil,
    arcScoresPut,arcScoresGet,words,arcScoresReady,arcScoresFieldPrepend,← arcScoresFieldReverse,
    List.append_nil,List.reverse_reverse,List.length_reverse] at choose readSource readDestination sendGraph restoreGraph sendRow sendTarget restoreTarget save
  change ArcScoresRun (arcScoresCfg (some arcScoresStart)
      {words with live := encodeSteinerUnaryGraphArcScore rows row target})
      (arcScoresCfg (some (.move .saveRecord)) {words with answer := score}) t at child
  have childShape : encodeSteinerUnaryGraphArcScore rows row target = K++(arc++G) := by
    rw [arcScoresChildFrame]
    simp only [K,G,arc,U,V,List.append_assoc]
  have endpointFeed : ArcScoresRun (arcScoresCfg (some (.move .sendArc)) {words with live := G,arc := rowStore})
      (arcScoresCfg (some (.move .sendTarget)) {words with live := arc++G}) (arc.length+1) := by
    simpa only [reverseRow,storedLength,words,arcScoresReady] using sendRow
  rw [childShape] at child
  simp only [words,arcScoresReady] at child endpointFeed
  have read := arcScoresThen (arcScoresThen choose readSource) readDestination
  have loadGraph := arcScoresThen (arcScoresThen read sendGraph) restoreGraph
  have prepare := arcScoresThen (arcScoresThen (arcScoresThen loadGraph endpointFeed) sendTarget) restoreTarget
  have all := arcScoresThen (arcScoresThen prepare child) save
  change ArcScoresRun (arcScoresCfg (some .choose) (arcScoresReady K G (arc++cursor) output))
    (arcScoresCfg (some .choose) (arcScoresReady K G cursor (score.reverse++output))) _
  simp only [arc,arcScoresReady,List.append_assoc] at all ⊢
  apply arcScoresWithin all
  change 1+(row.1.val+1)+(row.2.val+1)+(G.length+1)+(G.length+1)+(arc.length+1)+
    (K.length+1)+(K.length+1)+t+(score.length+1) ≤
      t+2*arc.length+2*(K.length+G.length)+score.length+7
  have arcLength : arc.length = row.1.val+row.2.val+2 := by
    simp only [arc,U,V,List.length_append,arcScoresFieldLength]
    omega
  omega

private def arcScoresScoredWord {n : ℕ} (rows pending : List (Fin n × Fin n)) (target : Fin n) : List ArcScoresSymbol :=
  encodeSteinerUnaryArcSeedPairedRows (steinerUnaryDecreasingArcRows rows.toFinset pending target)

private theorem arcScoresScoredCons {n : ℕ} (rows pending : List (Fin n × Fin n)) (row : Fin n × Fin n)
    (target : Fin n) :
    arcScoresScoredWord rows (row::pending) target =
      steinerUnaryGraphArcScoreAnswer rows row target++arcScoresScoredWord rows pending target := by
  simp only [arcScoresScoredWord,steinerUnaryGraphArcScoreAnswer,steinerUnaryDecreasingArcRows,List.map_cons,
    List.map_nil,encodeSteinerUnaryArcSeedPairedRows,List.flatMap_cons,List.flatMap_nil,List.append_nil]

private theorem arcScoresScoreSize {n : ℕ} (rows : List (Fin n × Fin n)) (row : Fin n × Fin n) (target : Fin n) :
    (steinerUnaryGraphArcScoreAnswer rows row target).length ≤ 3*n+3 := by
  have shape : steinerUnaryGraphArcScoreAnswer rows row target =
      arcScoresField row.1.val++arcScoresField row.2.val++arcScoresField (hops rows.toFinset row.2 target)++
        [Sum.inr (Sum.inr (Sum.inl false))] := steinerUnaryGraphArcScoreAnswer_fields rows row target
  rw [shape]
  simp only [List.length_append,arcScoresFieldLength,List.length_singleton]
  have bounded := steinerHops_le_cap rows.toFinset row.2 target
  rw [Fintype.card_fin] at bounded
  have u := row.1.isLt
  have v := row.2.isLt
  omega

private theorem arcScoresAnswerSize {n : ℕ} (rows pending : List (Fin n × Fin n)) (target : Fin n) :
    (arcScoresScoredWord rows pending target).length ≤ pending.length*(3*n+3) := by
  induction pending with
  | nil => simp [arcScoresScoredWord,steinerUnaryDecreasingArcRows,encodeSteinerUnaryArcSeedPairedRows]
  | cons row pending ih =>
    rw [arcScoresScoredCons,List.length_append,List.length_cons,Nat.succ_mul]
    have score := arcScoresScoreSize rows row target
    omega

private theorem arcScoresRowCount {n : ℕ} (rows : List (Fin n × Fin n)) :
    rows.length ≤ (arcScoresRowsWord rows).length := by
  induction rows with
  | nil => rfl
  | cons row rows ih =>
    rw [arcScoresRowsCons,List.length_append,List.length_append,arcScoresFieldLength,arcScoresFieldLength,List.length_cons]
    omega

private theorem arcScoresDimensionBound {n : ℕ} (rows : List (Fin n × Fin n)) :
    n ≤ (arcScoresGraphWord rows).length := by
  rw [arcScoresGraphFields,List.length_append,arcScoresFieldLength]
  omega

private theorem arcScoresScorePolynomial_eval (X : ℕ) :
    steinerUnaryGraphArcScoreMachine_polytime.time.eval X = steinerUnaryGraphArcScoreTime X := by
  simp only [steinerUnaryGraphArcScoreMachine_polytime,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,
    Polynomial.eval_X,steinerUnaryGraphHopLookupPolynomial_eval,steinerUnaryGraphArcScoreTime]

private theorem arcScoresScoreTimeMono : Monotone steinerUnaryGraphArcScoreTime := by
  intro first last bound
  rw [← arcScoresScorePolynomial_eval,← arcScoresScorePolynomial_eval,Polynomial.eval_eq_sum_range,Polynomial.eval_eq_sum_range]
  exact Finset.sum_le_sum (fun _ _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left bound _))

private def arcScoresRecordBudget (X : ℕ) : ℕ := steinerUnaryGraphArcScoreTime (3*X)+9*X+10

private noncomputable def arcScoresRecordUniform {n : ℕ} (rows : List (Fin n × Fin n)) (target : Fin n)
    (row : Fin n × Fin n) (cursor output : List ArcScoresSymbol) :
    let K := arcScoresField target.val
    let G := arcScoresGraphWord rows
    let arc := arcScoresField row.1.val++arcScoresField row.2.val
    let score := steinerUnaryGraphArcScoreAnswer rows row target
    ArcScoresRun (arcScoresCfg (some .choose) (arcScoresReady K G (arc++cursor) output))
      (arcScoresCfg (some .choose) (arcScoresReady K G cursor (score.reverse++output))) (arcScoresRecordBudget (K.length+G.length)) := by
  let K := arcScoresField target.val
  let G := arcScoresGraphWord rows
  let X := K.length+G.length
  let arc := arcScoresField row.1.val++arcScoresField row.2.val
  let Q := encodeSteinerUnaryGraphArcScore rows row target
  let score := steinerUnaryGraphArcScoreAnswer rows row target
  have arcLength : arc.length = row.1.val+row.2.val+2 := by
    simp only [arc,List.length_append,arcScoresFieldLength]
    omega
  have graphSize : n ≤ G.length := arcScoresDimensionBound rows
  have source := row.1.isLt
  have destination := row.2.isLt
  have arcSize : arc.length ≤ 2*X := by omega
  have inputSize : Q.length = X+arc.length := by
    rw [show Q = arcScoresField target.val++(arcScoresField row.1.val++(arcScoresField row.2.val++G)) from
      arcScoresChildFrame rows row target]
    simp only [X,K,arc,List.length_append]
    omega
  have fees := arcScoresScoreTimeMono (show Q.length ≤ 3*X by omega)
  have scoreSize : score.length ≤ 3*n+3 := arcScoresScoreSize rows row target
  change ArcScoresRun (arcScoresCfg (some .choose) (arcScoresReady K G (arc++cursor) output))
    (arcScoresCfg (some .choose) (arcScoresReady K G cursor (score.reverse++output))) (arcScoresRecordBudget X)
  apply arcScoresWithin (arcScoresOneRecord rows target row cursor output)
  change steinerUnaryGraphArcScoreTime Q.length+2*arc.length+2*X+score.length+7 ≤ arcScoresRecordBudget X
  unfold arcScoresRecordBudget
  omega

private noncomputable def arcScoresLoop {n : ℕ} (rows pending : List (Fin n × Fin n)) (target : Fin n)
    (output : List ArcScoresSymbol) :
    let K := arcScoresField target.val
    let G := arcScoresGraphWord rows
    let bound := arcScoresRecordBudget (K.length+G.length)
    ArcScoresRun (arcScoresCfg (some .choose) (arcScoresReady K G (arcScoresRowsWord pending) output))
      (arcScoresCfg (some (.move .clearGraph))
        (arcScoresReady K G [] ((arcScoresScoredWord rows pending target).reverse++output)))
      (pending.length*bound+1) := by
  induction pending generalizing output with
  | nil =>
    dsimp only
    simp only [List.length_nil,Nat.zero_mul,Nat.zero_add]
    exact arcScoresOne (arcScoresChooseEmpty (arcScoresReady (arcScoresField target.val) (arcScoresGraphWord rows) [] output))
  | cons row pending ih =>
    let score := steinerUnaryGraphArcScoreAnswer rows row target
    have first := arcScoresRecordUniform rows target row (arcScoresRowsWord pending) output
    have tail := ih (score.reverse++output)
    have all := arcScoresThen first tail
    dsimp only
    rw [arcScoresRowsCons,arcScoresScoredCons,List.reverse_append,List.append_assoc]
    simp only [List.append_assoc] at all
    apply arcScoresWithin all
    simp only [List.length_cons,Nat.succ_mul,Nat.add_comm,Nat.add_left_comm]
    exact le_rfl

private def arcScoresFinish (key graph output : List ArcScoresSymbol) :
    ArcScoresRun (arcScoresCfg (some (.move .clearGraph)) (arcScoresReady key graph [] output.reverse))
      (arcScoresCfg none {answer := output}) (graph.length+key.length+output.length+3) := by
  have g := arcScoresMove .clearGraph graph.reverse {target := key.reverse,output := output.reverse}
  have k := arcScoresMove .clearTarget key.reverse {output := output.reverse}
  have done := arcScoresMove .output output.reverse {}
  simp only [arcScoresMoveFrom,arcScoresMoveTo,arcScoresMoveAfter,arcScoresPrepend,List.foldl_cons,List.foldl_nil,
    arcScoresPut,arcScoresGet,List.reverse_reverse,List.length_reverse,List.append_nil] at g k done
  apply arcScoresWithin (arcScoresThen (arcScoresThen g k) done)
  omega

/-- The polynomial covers the whole original row stream, including
repeated rows, and copies of every intermediate native record. -/
def steinerUnaryGraphArcScoresTime (X : ℕ) : ℕ := X*(steinerUnaryGraphArcScoreTime (3*X)+12*X+13)+4*X+7

/-- Score every raw graph arc in exactly the original order. -/
noncomputable def steinerUnaryGraphArcScoresMachine_run {n : ℕ} (rows : List (Fin n × Fin n)) (target : Fin n) :
    let input := encodeSteinerUnaryGraphArcScores rows target
    TM2OutputsInTime steinerUnaryGraphArcScoresMachine input (some (steinerUnaryGraphArcScoresAnswer rows target))
      (steinerUnaryGraphArcScoresTime input.length) := by
  let K := arcScoresField target.val
  let G := arcScoresGraphWord rows
  let output := steinerUnaryGraphArcScoresAnswer rows target
  let X := K.length+G.length
  let bound := arcScoresRecordBudget X
  let m := rows.length
  have initial := arcScoresStartScan rows target
  have loop := arcScoresLoop rows rows target []
  change ArcScoresRun (arcScoresCfg (some .choose) (arcScoresReady K G (arcScoresRowsWord rows) []))
    (arcScoresCfg (some (.move .clearGraph)) (arcScoresReady K G [] (output.reverse++[]))) (m*bound+1) at loop
  rw [List.append_nil] at loop
  have all := arcScoresThen (arcScoresThen initial loop) (arcScoresFinish K G output)
  change ArcScoresRun (initList steinerUnaryGraphArcScoresMachine (encodeSteinerUnaryGraphArcScores rows target))
    (haltList steinerUnaryGraphArcScoresMachine output) (steinerUnaryGraphArcScoresTime (K++G).length)
  rw [arcScoresHalt,List.length_append]
  apply arcScoresWithin all
  change K.length+2*G.length+n+3+(m*bound+1)+(G.length+K.length+output.length+3) ≤ steinerUnaryGraphArcScoresTime X
  have vertices : n ≤ G.length := arcScoresDimensionBound rows
  have counted := arcScoresRowCount rows
  have layout : G.length = n+1+(arcScoresRowsWord rows).length := by
    have shape := congrArg List.length (arcScoresGraphFields rows)
    simpa only [List.length_append,arcScoresFieldLength] using shape
  have rowsCount : m ≤ X := by omega
  have total := arcScoresAnswerSize rows rows target
  change output.length ≤ m*(3*n+3) at total
  have time : m*bound+m*(3*n+3) ≤ X*(bound+3*X+3) := calc
    _ = m*(bound+(3*n+3)) := (Nat.mul_add _ _ _).symm
    _ ≤ X*(bound+3*X+3) := by
      have nFits : n ≤ X := by omega
      rw [Nat.add_assoc]
      gcongr
  calc
    _ ≤ X*(bound+3*X+3)+4*X+7 := by omega
    _ = steinerUnaryGraphArcScoresTime X := by unfold steinerUnaryGraphArcScoresTime bound arcScoresRecordBudget; ring

/-- The graph and target frame has a native polynomial transition bound. -/
noncomputable def steinerUnaryGraphArcScoresMachine_polytime :
    TM2ComputableInPolyTime
      (fun input : Σ n : ℕ, List (Fin n × Fin n) × Fin n => encodeSteinerUnaryGraphArcScores input.2.1 input.2.2)
      id (fun input => steinerUnaryGraphArcScoresAnswer input.2.1 input.2.2) where
  tm := steinerUnaryGraphArcScoresMachine
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time := Polynomial.X*(steinerUnaryGraphArcScoreMachine_polytime.time.comp (Polynomial.C 3*Polynomial.X)+
    Polynomial.C 12*Polynomial.X+Polynomial.C 13)+Polynomial.C 4*Polynomial.X+Polynomial.C 7
  outputsFun input := by
    simpa only [Equiv.refl,List.map_id_fun,id_eq,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,
      Polynomial.eval_X,Polynomial.eval_comp,arcScoresScorePolynomial_eval,steinerUnaryGraphArcScoresTime] using
      steinerUnaryGraphArcScoresMachine_run input.2.1 input.2.2

end OnlineReachabilityPreservers
