import OnlineReachabilityPreservers.SteinerUnaryDecreasingArcMachine

/-! Follow the ordered decreasing arcs on a fixed table of exact hop scores. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev ScoredPathSymbol := SteinerGraphSeedStartSymbol

private def scoredPathTally : ScoredPathSymbol := steinerGraphSeedWordSymbol (some true)
private def scoredPathFieldEnd : ScoredPathSymbol := steinerGraphSeedWordSymbol none
private def scoredPathSuccess : ScoredPathSymbol := Sum.inl ()
private abbrev scoredPathTallies (n : ℕ) := List.replicate n scoredPathTally

private def scoredPathValue : Option ℕ → List ScoredPathSymbol
  | none => []
  | some v => scoredPathTallies v++[scoredPathFieldEnd]

private theorem scoredPathValue_injective : Function.Injective scoredPathValue := by
  intro x y same
  have lengths := congrArg List.length same
  cases x <;> cases y <;> simp [scoredPathValue] at lengths ⊢
  exact lengths

/-- The first row that matches the current source and remaining hop count. -/
def steinerScoredNext {N : ℕ} (rows : SteinerArcSeedPairRequest N) (source remaining : ℕ) : Option ℕ :=
  (rows.find? (fun row => decide (source = row.1.1 ∧ row.2.1.val = remaining))).map fun row => row.1.2

private theorem scoredPathValue_next {N : ℕ} (rows : SteinerArcSeedPairRequest N) (source remaining : ℕ) :
    scoredPathValue (steinerScoredNext rows source remaining) = steinerUnaryDecreasingArcAnswer rows source remaining := by
  unfold steinerScoredNext steinerUnaryDecreasingArcAnswer
  cases rows.find? (fun row => decide (source = row.1.1 ∧ row.2.1.val = remaining)) <;> rfl

/-- Following the exact scored rows uses the same first outgoing arc as
the source path reconstruction. -/
theorem steinerScoredNext_hops {n : ℕ} (G : Arcs (Fin n)) (arcs : List (Fin n × Fin n))
    (source target : Fin n) (remaining : ℕ) :
    steinerScoredNext (steinerUnaryDecreasingArcRows G arcs target) source.val remaining =
      (steinerFindDecreasingArc arcs (fun v => hops G v target) source remaining).map (fun arc => arc.2.val) := by
  apply scoredPathValue_injective
  rw [scoredPathValue_next,steinerUnaryDecreasingArcAnswer_source]
  cases steinerFindDecreasingArc arcs (fun v => hops G v target) source remaining <;> rfl

/-- Follow the scored table for the requested number of steps. A missing
next arc terminates the computation with failure. -/
def steinerPathFromScores {N : ℕ} (rows : SteinerArcSeedPairRequest N) : ℕ → ℕ → Option (List (ℕ × ℕ))
  | 0,_ => some []
  | remaining+1,source =>
    (steinerScoredNext rows source remaining).bind fun next =>
      (steinerPathFromScores rows remaining next).map ((source,next)::·)

private theorem scoredPath_reachable {n : ℕ} (arcs : List (Fin n × Fin n)) (target : Fin n)
    (depth : ℕ) (source : Fin n) (distance : hops arcs.toFinset source target = depth)
    (valid : depth ≤ Fintype.card (Fin n)) :
    steinerPathFromScores (steinerUnaryDecreasingArcRows arcs.toFinset arcs target) depth source.val =
      (steinerPathFromHopColumn arcs (fun v => hops arcs.toFinset v target) target depth source).map
        (List.map steinerUnaryArcValues) := by
  induction depth generalizing source with
  | zero =>
    have reached := (steinerHops_le_iff_reachIn arcs.toFinset source target (Nat.zero_le _)).mp distance.le
    have equal : source = target := by simpa [reachIn] using reached
    simp [steinerPathFromScores,steinerPathFromHopColumn,equal]
  | succ remaining ih =>
    rw [steinerPathFromScores,steinerScoredNext_hops,steinerPathFromHopColumn]
    cases selected : steinerFindDecreasingArc arcs (fun v => hops arcs.toFinset v target) source remaining with
    | none => rfl
    | some arc =>
      have found : arcs.find? (fun edge => decide (source = edge.1 ∧ hops arcs.toFinset edge.2 target = remaining)) =
          some arc := selected
      have accepted := List.find?_some found
      obtain ⟨starts,next⟩ := of_decide_eq_true accepted
      have tail := ih arc.2 next (by omega)
      simp only [Option.map_some,Option.bind_some,tail]
      cases steinerPathFromHopColumn arcs (fun v => hops arcs.toFinset v target) target remaining arc.2 <;>
        simp [steinerUnaryArcValues,starts]

private theorem scoredPath_unreachable {n : ℕ} (arcs : List (Fin n × Fin n)) (source target : Fin n)
    (missing : ¬ Reach arcs.toFinset source target) :
    steinerPathFromScores (steinerUnaryDecreasingArcRows arcs.toFinset arcs target)
      (hops arcs.toFinset source target) source.val = none := by
  let size := Fintype.card (Fin n)
  have greater : ¬ hops arcs.toFinset source target ≤ size :=
    fun inside => missing ((hops_le_vertices_iff arcs.toFinset source target).mp inside)
  have cap := steinerHops_le_cap arcs.toFinset source target
  have exactDepth : hops arcs.toFinset source target = size+1 := by
    change hops arcs.toFinset source target ≤ size+1 at cap
    omega
  rw [exactDepth,steinerPathFromScores,steinerScoredNext_hops]
  cases selected : steinerFindDecreasingArc arcs (fun v => hops arcs.toFinset v target) source size with
  | none => rfl
  | some arc =>
    have found : arcs.find? (fun edge => decide (source = edge.1 ∧ hops arcs.toFinset edge.2 target = size)) =
        some arc := selected
    have accepted := List.find?_some found
    obtain ⟨starts,inside⟩ := of_decide_eq_true accepted
    have edge : Edge arcs.toFinset source arc.2 := by
      rw [starts]
      exact List.mem_toFinset.mpr (List.mem_of_find?_eq_some found)
    have reaches := (hops_le_vertices_iff arcs.toFinset arc.2 target).mp inside.le
    exact (missing (reaches.head edge)).elim

/-- At the exact source-to-target distance, following the scored table
implements the full shortest-path answer, including the unreachable case. -/
theorem steinerPathFromScores_hops {n : ℕ} (arcs : List (Fin n × Fin n)) (source target : Fin n) :
    steinerPathFromScores (steinerUnaryDecreasingArcRows arcs.toFinset arcs target)
      (hops arcs.toFinset source target) source.val =
    (steinerShortestPathFromHopColumn arcs (fun v => hops arcs.toFinset v target) source target).map
      (List.map steinerUnaryArcValues) := by
  by_cases reaches : Reach arcs.toFinset source target
  · have bound := (hops_spec reaches).1
    have boundN : hops arcs.toFinset source target ≤ n := by simpa only [Fintype.card_fin] using bound
    simpa [steinerShortestPathFromHopColumn,boundN] using
      scoredPath_reachable arcs target (hops arcs.toFinset source target) source rfl bound
  · have out : ¬ hops arcs.toFinset source target ≤ n := fun inside =>
      reaches ((hops_le_vertices_iff arcs.toFinset source target).mp (by simpa only [Fintype.card_fin] using inside))
    simpa [steinerShortestPathFromHopColumn,out] using scoredPath_unreachable arcs source target reaches

/-- A leading symbol distinguishes the empty successful path from failure. -/
def encodeSteinerUnaryScoredPathAnswer : Option (List (ℕ × ℕ)) → List ScoredPathSymbol
  | none => []
  | some path => scoredPathSuccess::(encodeSteinerUnaryArcRows path).map steinerGraphSeedWordSymbol

private abbrev ScoredPathChild := steinerUnaryDecreasingArcMachine
private instance : Fintype ScoredPathChild.Λ := ScoredPathChild.ΛFin
private instance : Fintype ScoredPathChild.σ := ScoredPathChild.σFin

private inductive ScoredPathMove where
  | archiveScores | copyScores | restoreScores | copyFuel | restoreFuel | copySource | saveSource | saveDestination
  | clearScores (success : Bool) | clearSource (success : Bool) | clearFuel (success : Bool) | finish (success : Bool)
  deriving DecidableEq

private instance : Fintype ScoredPathMove where
  elems := {.archiveScores,.copyScores,.restoreScores,.copyFuel,.restoreFuel,.copySource,.saveSource,.saveDestination,
    .clearScores false,.clearScores true,.clearSource false,.clearSource true,.clearFuel false,.clearFuel true,
    .finish false,.finish true}
  complete := by intro part; cases part <;> simp

private inductive ScoredPathLabel where
  | readSource | readFuel | choose | inspect
  | move (part : ScoredPathMove)
  | pick (label : ScoredPathChild.Λ)
  deriving Fintype

private inductive ScoredPathPort where
  | live | result | fuel | table | current | spare | path
  deriving DecidableEq

private def scoredPathSlot : ScoredPathPort → Fin 10
  | .live => 0
  | .result => 4
  | .fuel => 5
  | .table => 6
  | .current => 7
  | .spare => 8
  | .path => 9

private abbrev ScoredPathRegister := Option ScoredPathSymbol × ScoredPathChild.σ
private abbrev ScoredPathCode := StackMachineTag.Program (Fin 10) ScoredPathSymbol ScoredPathLabel ScoredPathRegister

private def scoredPathInitial : ScoredPathRegister := (none,ScoredPathChild.initialState)
private def scoredPathNext (label : ScoredPathLabel) : ScoredPathCode :=
  load (fun _ => scoredPathInitial) (goto fun _ => label)
private def scoredPathStop : ScoredPathCode := load (fun _ => scoredPathInitial) halt
private def scoredPathPop (port : ScoredPathPort) (rest : ScoredPathCode) : ScoredPathCode :=
  pop (scoredPathSlot port) (fun _ symbol => (symbol,ScoredPathChild.initialState)) rest
private def scoredPathKeep (ports : List ScoredPathPort) (rest : ScoredPathCode) : ScoredPathCode :=
  ports.foldr (fun port code => push (scoredPathSlot port) (fun r => r.1.getD scoredPathFieldEnd) code) rest

private def scoredPathMoveFrom : ScoredPathMove → ScoredPathPort
  | .archiveScores => .live
  | .copyScores | .clearScores _ => .table
  | .restoreScores | .restoreFuel | .saveSource => .spare
  | .copyFuel | .clearFuel _ => .fuel
  | .copySource | .clearSource _ => .current
  | .saveDestination => .result
  | .finish _ => .path

private def scoredPathMoveTo : ScoredPathMove → List ScoredPathPort
  | .archiveScores | .restoreScores => [.table]
  | .copyScores | .copyFuel | .copySource => [.live,.spare]
  | .restoreFuel => [.fuel]
  | .saveSource => [.path]
  | .saveDestination => [.current,.path]
  | .finish true => [.live]
  | _ => []

private def scoredPathStart : ScoredPathLabel := .pick ScoredPathChild.main

private def scoredPathReturnLabel : ScoredPathMove → Option ScoredPathLabel
  | .archiveScores => some .choose
  | .copyScores => some (.move .restoreScores)
  | .restoreScores => some (.move .copyFuel)
  | .copyFuel => some (.move .restoreFuel)
  | .restoreFuel => some (.move .copySource)
  | .copySource => some (.move .saveSource)
  | .saveSource => some scoredPathStart
  | .saveDestination => some .choose
  | .clearScores success => some (.move (.clearSource success))
  | .clearSource success => some (.move (.clearFuel success))
  | .clearFuel success => some (.move (.finish success))
  | .finish _ => none

private def scoredPathReturnPrefix : ScoredPathMove → Option ScoredPathSymbol
  | .restoreScores => some scoredPathFieldEnd
  | .finish true => some scoredPathSuccess
  | _ => none

private def scoredPathMoveAfter (part : ScoredPathMove) : ScoredPathCode :=
  let next := (scoredPathReturnLabel part).elim scoredPathStop scoredPathNext
  (scoredPathReturnPrefix part).elim next (fun symbol => push (scoredPathSlot .live) (fun _ => symbol) next)

private def scoredPathTag :
    StackMachineTag ScoredPathSymbol ScoredPathSymbol ScoredPathChild.Λ ScoredPathLabel
      ScoredPathChild.σ ScoredPathRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister r := (none,r)
  readRegister := Prod.snd
  writeLabel := .pick
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def scoredPathSlots : Fin 5 ↪ Fin 10 where
  toFun i := ⟨i.val,i.isLt.trans (by decide)⟩
  inj' := fun _ _ same => Fin.ext (congrArg (Fin.val : Fin 10 → ℕ) same)

private def scoredPathPickCode : ScoredPathLabel → StackMachineTag.Program (Fin 5) ScoredPathSymbol
    ScoredPathLabel ScoredPathRegister
  | .pick label => scoredPathTag.returningStatement .inspect (ScoredPathChild.m label)
  | _ => halt

private def scoredPathProgram : ScoredPathLabel → ScoredPathCode
  | .readSource => scoredPathPop .live <| scoredPathKeep [.current] <|
      branch (fun r => decide (r.1 = some scoredPathFieldEnd)) (scoredPathNext .readFuel) (scoredPathNext .readSource)
  | .readFuel => scoredPathPop .live <|
      branch (fun r => decide (r.1 = some scoredPathFieldEnd)) (scoredPathNext (.move .archiveScores))
        (scoredPathKeep [.fuel] (scoredPathNext .readFuel))
  | .choose => scoredPathPop .fuel <| branch (fun r => r.1.isSome)
      (scoredPathNext (.move .copyScores)) (scoredPathNext (.move (.clearScores true)))
  | .inspect => peek (scoredPathSlot .result) (fun _ s => (s,ScoredPathChild.initialState)) <|
      branch (fun r => r.1.isSome) (scoredPathNext (.move .saveDestination))
        (scoredPathNext (.move (.clearScores false)))
  | .move part => scoredPathPop (scoredPathMoveFrom part) <|
      branch (fun r => r.1.isSome)
        (scoredPathKeep (scoredPathMoveTo part) (scoredPathNext (.move part))) (scoredPathMoveAfter part)
  | .pick label => StackIndexEmbedding.statement scoredPathSlots (scoredPathPickCode (.pick label))

/-- Repeatedly select the first decreasing arc with the live source
and one fewer remaining step. Restore the original table for each call. -/
abbrev steinerUnaryScoredPathMachine : FinTM2 where
  K := Fin 10
  k₀ := 0
  k₁ := 0
  Γ _ := ScoredPathSymbol
  Λ := ScoredPathLabel
  main := .readSource
  σ := ScoredPathRegister
  initialState := scoredPathInitial
  m := scoredPathProgram

private def scoredPathField (value : ℕ) : List ScoredPathSymbol := scoredPathTallies value++[scoredPathFieldEnd]
private def scoredPathTable {N : ℕ} (rows : SteinerArcSeedPairRequest N) : List ScoredPathSymbol :=
  encodeSteinerUnaryArcSeedPairedRows rows++[steinerSeedIndexFieldEnd true]

/-- The starting label and exact distance precede the scored row table. -/
def encodeSteinerUnaryScoredPathInput {N : ℕ} (rows : SteinerArcSeedPairRequest N) (source distance : ℕ) :
    List ScoredPathSymbol :=
  scoredPathField source++scoredPathField distance++scoredPathTable rows

theorem encodeSteinerUnaryScoredPathInput_eq {N : ℕ} (rows : SteinerArcSeedPairRequest N) (source distance : ℕ) :
    encodeSteinerUnaryScoredPathInput rows source distance =
      (encodeSteinerUnaryRoundPriorVector [source,distance]).map (Sum.inr ∘ Sum.inr)++
        encodeSteinerUnaryArcSeedPairedRows rows++[steinerSeedIndexFieldEnd true] := by
  simp only [encodeSteinerUnaryScoredPathInput,scoredPathField,scoredPathTable,scoredPathTallies,scoredPathTally,
    scoredPathFieldEnd,encodeSteinerUnaryRoundPriorVector,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.map_append,List.map_replicate,List.map_singleton,List.append_assoc]
  rfl

@[ext]
private structure ScoredPathWords where
  live : List ScoredPathSymbol := []
  result : List ScoredPathSymbol := []
  fuel : List ScoredPathSymbol := []
  table : List ScoredPathSymbol := []
  current : List ScoredPathSymbol := []
  spare : List ScoredPathSymbol := []
  path : List ScoredPathSymbol := []

private def scoredPathGet (words : ScoredPathWords) : ScoredPathPort → List ScoredPathSymbol
  | .live => words.live
  | .result => words.result
  | .fuel => words.fuel
  | .table => words.table
  | .current => words.current
  | .spare => words.spare
  | .path => words.path

private def scoredPathPut (words : ScoredPathWords) (port : ScoredPathPort) (data : List ScoredPathSymbol) : ScoredPathWords :=
  match port with
  | .live => {words with live := data}
  | .result => {words with result := data}
  | .fuel => {words with fuel := data}
  | .table => {words with table := data}
  | .current => {words with current := data}
  | .spare => {words with spare := data}
  | .path => {words with path := data}

private def scoredPathTapes (words : ScoredPathWords) (i : Fin 10) : List ScoredPathSymbol :=
  if i = 0 then words.live else if i = 4 then words.result else if i = 5 then words.fuel else if i = 6 then words.table
  else if i = 7 then words.current else if i = 8 then words.spare else if i = 9 then words.path else []

private def scoredPathCfg (label : Option ScoredPathLabel) (words : ScoredPathWords) : steinerUnaryScoredPathMachine.Cfg :=
  ⟨label,scoredPathInitial,scoredPathTapes words⟩

private abbrev ScoredPathRun (a b : steinerUnaryScoredPathMachine.Cfg) (time : ℕ) :=
  EvalsToInTime steinerUnaryScoredPathMachine.step a (some b) time

private def scoredPathOne {a b : steinerUnaryScoredPathMachine.Cfg}
    (move : steinerUnaryScoredPathMachine.step a = some b) : ScoredPathRun a b 1 := ⟨⟨1,move⟩,le_rfl⟩

private def scoredPathThen {a b c : steinerUnaryScoredPathMachine.Cfg} {x y : ℕ}
    (first : ScoredPathRun a b x) (second : ScoredPathRun b c y) : ScoredPathRun a c (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ first second

private def scoredPathWithin {a b : steinerUnaryScoredPathMachine.Cfg} {x y : ℕ}
    (run : ScoredPathRun a b x) (fits : x ≤ y) : ScoredPathRun a b y :=
  ⟨run.toEvalsTo,run.steps_le_m.trans fits⟩

private theorem scoredPathRead (words : ScoredPathWords) (port : ScoredPathPort) :
    scoredPathTapes words (scoredPathSlot port) = scoredPathGet words port := by
  cases port <;> rfl

private theorem scoredPathWrite (words : ScoredPathWords) (port : ScoredPathPort) (data : List ScoredPathSymbol) :
    Function.update (scoredPathTapes words) (scoredPathSlot port) data =
      scoredPathTapes (scoredPathPut words port data) := by
  cases port <;> funext i <;> fin_cases i <;> rfl

private theorem scoredPathGetPut (words : ScoredPathWords) (port read : ScoredPathPort) (data : List ScoredPathSymbol) :
    scoredPathGet (scoredPathPut words port data) read = if read = port then data else scoredPathGet words read := by
  cases port <;> cases read <;> rfl

private theorem scoredPathPutPut (words : ScoredPathWords) (port : ScoredPathPort)
    (first second : List ScoredPathSymbol) :
    scoredPathPut (scoredPathPut words port first) port second = scoredPathPut words port second := by
  cases port <;> rfl

private theorem scoredPathWordsEq {a b : ScoredPathWords} (equal : ∀ port, scoredPathGet a port = scoredPathGet b port) :
    a = b :=
  ScoredPathWords.ext (equal .live) (equal .result) (equal .fuel) (equal .table)
    (equal .current) (equal .spare) (equal .path)

private def scoredPathPrepend (ports : List ScoredPathPort) (data : List ScoredPathSymbol)
    (words : ScoredPathWords) : ScoredPathWords :=
  ports.foldl (fun ws port => scoredPathPut ws port (data++scoredPathGet ws port)) words

private theorem scoredPathPrependRead (ports : List ScoredPathPort) (unique : ports.Nodup)
    (data : List ScoredPathSymbol) (words : ScoredPathWords) (port : ScoredPathPort) :
    scoredPathGet (scoredPathPrepend ports data words) port =
      if port ∈ ports then data++scoredPathGet words port else scoredPathGet words port := by
  induction ports generalizing words with
  | nil => simp [scoredPathPrepend]
  | cons first rest ih =>
    let next := scoredPathPut words first (data++scoredPathGet words first)
    have separate := List.nodup_cons.mp unique
    change scoredPathGet (scoredPathPrepend rest data next) port =
      if port ∈ first::rest then data++scoredPathGet words port else scoredPathGet words port
    rw [ih separate.2,scoredPathGetPut]
    by_cases same : port = first
    · subst port; simp [separate.1]
    · simp [same,List.mem_cons]

private theorem scoredPathPrependEmpty (ports : List ScoredPathPort) (unique : ports.Nodup) (words : ScoredPathWords) :
    scoredPathPrepend ports [] words = words := by
  apply scoredPathWordsEq
  intro port
  simp only [scoredPathPrependRead ports unique,List.nil_append,ite_self]

private theorem scoredPathPrependAppend (ports : List ScoredPathPort) (unique : ports.Nodup)
    (first second : List ScoredPathSymbol) (words : ScoredPathWords) :
    scoredPathPrepend ports first (scoredPathPrepend ports second words) = scoredPathPrepend ports (first++second) words := by
  apply scoredPathWordsEq
  intro port
  by_cases present : port ∈ ports <;> simp [scoredPathPrependRead ports unique,present,List.append_assoc]

private theorem scoredPathPrependWrite (ports : List ScoredPathPort) (unique : ports.Nodup)
    (part : ScoredPathPort) (apart : part ∉ ports) (prefixWord data : List ScoredPathSymbol) (words : ScoredPathWords) :
    scoredPathPrepend ports prefixWord (scoredPathPut words part data) =
      scoredPathPut (scoredPathPrepend ports prefixWord words) part data := by
  apply scoredPathWordsEq
  intro port
  by_cases same : port = part
  · subst port
    simp [scoredPathPrependRead ports unique,scoredPathGetPut,apart]
  · simp [scoredPathPrependRead ports unique,scoredPathGetPut,same]

private theorem scoredPathKeepStepAux (ports : List ScoredPathPort) (symbol : ScoredPathSymbol)
    (rest : ScoredPathCode) (words : ScoredPathWords) :
    TM2.stepAux (scoredPathKeep ports rest) (some symbol,ScoredPathChild.initialState) (scoredPathTapes words) =
      TM2.stepAux rest (some symbol,ScoredPathChild.initialState) (scoredPathTapes (scoredPathPrepend ports [symbol] words)) := by
  induction ports generalizing words with
  | nil => rfl
  | cons port ports ih =>
    change TM2.stepAux (scoredPathKeep ports rest) (some symbol,ScoredPathChild.initialState)
      (Function.update (scoredPathTapes words) (scoredPathSlot port)
        (symbol::scoredPathTapes words (scoredPathSlot port))) = _
    rw [scoredPathRead,scoredPathWrite]
    exact ih _

private theorem scoredPathMoveUnique (part : ScoredPathMove) : (scoredPathMoveTo part).Nodup := by
  cases part
  all_goals first | decide | (rename_i success; cases success <;> decide)

private theorem scoredPathMoveApart (part : ScoredPathMove) : scoredPathMoveFrom part ∉ scoredPathMoveTo part := by
  cases part
  all_goals first | decide | (rename_i success; cases success <;> decide)

private def scoredPathFinalWords (part : ScoredPathMove) (words : ScoredPathWords) : ScoredPathWords :=
  (scoredPathReturnPrefix part).elim words (fun symbol => {words with live := symbol::words.live})

private theorem scoredPathMoveOne (part : ScoredPathMove) (symbol : ScoredPathSymbol) (tail : List ScoredPathSymbol)
    (words : ScoredPathWords) :
    steinerUnaryScoredPathMachine.step
      (scoredPathCfg (some (.move part)) (scoredPathPut words (scoredPathMoveFrom part) (symbol::tail))) =
      some (scoredPathCfg (some (.move part))
        (scoredPathPut (scoredPathPrepend (scoredPathMoveTo part) [symbol] words) (scoredPathMoveFrom part) tail)) := by
  change some (TM2.stepAux (scoredPathProgram (.move part)) scoredPathInitial
    (scoredPathTapes (scoredPathPut words (scoredPathMoveFrom part) (symbol::tail)))) = _
  simp only [scoredPathProgram,scoredPathPop,TM2.stepAux,scoredPathRead,scoredPathGetPut,ite_true,
    List.head?_cons,List.tail_cons,Option.isSome_some,Bool.cond_true,scoredPathWrite,scoredPathPutPut]
  rw [scoredPathKeepStepAux,scoredPathPrependWrite _ (scoredPathMoveUnique part) _ (scoredPathMoveApart part)]
  rfl

private theorem scoredPathMoveLast (part : ScoredPathMove) (words : ScoredPathWords) :
    steinerUnaryScoredPathMachine.step
      (scoredPathCfg (some (.move part)) (scoredPathPut words (scoredPathMoveFrom part) [])) =
      some (scoredPathCfg (scoredPathReturnLabel part) (scoredPathFinalWords part (scoredPathPut words (scoredPathMoveFrom part) []))) := by
  change some (TM2.stepAux (scoredPathProgram (.move part)) scoredPathInitial
    (scoredPathTapes (scoredPathPut words (scoredPathMoveFrom part) []))) = _
  simp only [scoredPathProgram,scoredPathPop,TM2.stepAux,scoredPathRead,scoredPathGetPut,ite_true,
    List.head?_nil,List.tail_nil,Option.isSome_none,Bool.cond_false,scoredPathWrite,scoredPathPutPut]
  unfold scoredPathMoveAfter scoredPathFinalWords
  cases output : scoredPathReturnPrefix part with
  | none => cases scoredPathReturnLabel part <;> rfl
  | some symbol =>
    change some (TM2.stepAux ((scoredPathReturnLabel part).elim scoredPathStop scoredPathNext) _ (Function.update _ _ _)) = _
    rw [scoredPathWrite]
    cases scoredPathReturnLabel part <;> rfl

private def scoredPathMove (part : ScoredPathMove) (source : List ScoredPathSymbol) (words : ScoredPathWords) :
    ScoredPathRun (scoredPathCfg (some (.move part)) (scoredPathPut words (scoredPathMoveFrom part) source))
      (scoredPathCfg (scoredPathReturnLabel part) (scoredPathFinalWords part (scoredPathPut
        (scoredPathPrepend (scoredPathMoveTo part) source.reverse words) (scoredPathMoveFrom part) []))) (source.length+1) := by
  induction source generalizing words with
  | nil =>
    rw [List.reverse_nil,scoredPathPrependEmpty _ (scoredPathMoveUnique part)]
    exact scoredPathOne (scoredPathMoveLast part words)
  | cons symbol source ih =>
    have first := scoredPathOne (scoredPathMoveOne part symbol source words)
    have all := scoredPathThen first (ih (scoredPathPrepend (scoredPathMoveTo part) [symbol] words))
    rw [scoredPathPrependAppend _ (scoredPathMoveUnique part)] at all
    simpa only [List.reverse_cons,List.length_cons,Nat.add_comm] using all

private theorem scoredPathFieldReverse (n : ℕ) : (scoredPathField n).reverse = scoredPathFieldEnd::scoredPathTallies n := by
  simp only [scoredPathField,scoredPathTallies,List.reverse_append,List.reverse_singleton,List.reverse_replicate,
    List.singleton_append]

private theorem scoredPathFieldPrepend (n : ℕ) (tail : List ScoredPathSymbol) :
    scoredPathTallies n++scoredPathFieldEnd::tail = scoredPathField n++tail := by
  simp only [scoredPathField,List.append_assoc,List.singleton_append]

private theorem scoredPathFieldLength (n : ℕ) : (scoredPathField n).length = n+1 := by
  simp only [scoredPathField,List.length_append,List.length_replicate,List.length_singleton]

private theorem scoredPathSourceStep (last : Bool) (word : List ScoredPathSymbol) (words : ScoredPathWords) :
    let symbol := if last then scoredPathFieldEnd else scoredPathTally
    steinerUnaryScoredPathMachine.step (scoredPathCfg (some .readSource) {words with live := symbol::word}) =
      some (scoredPathCfg (some (if last then .readFuel else .readSource)) {words with live := word,current := symbol::words.current}) := by
  cases last with
  | false =>
    change some (⟨some .readSource,scoredPathInitial,Function.update (Function.update
      (scoredPathTapes {words with live := scoredPathTally::word}) (scoredPathSlot .live) word)
        (scoredPathSlot .current) (scoredPathTally::words.current)⟩ : steinerUnaryScoredPathMachine.Cfg) = _
    rw [scoredPathWrite,scoredPathWrite]
    rfl
  | true =>
    change some (⟨some .readFuel,scoredPathInitial,Function.update (Function.update
      (scoredPathTapes {words with live := scoredPathFieldEnd::word}) (scoredPathSlot .live) word)
        (scoredPathSlot .current) (scoredPathFieldEnd::words.current)⟩ : steinerUnaryScoredPathMachine.Cfg) = _
    rw [scoredPathWrite,scoredPathWrite]
    rfl

private def scoredPathReadSource (source : ℕ) (word : List ScoredPathSymbol) (words : ScoredPathWords) :
    ScoredPathRun (scoredPathCfg (some .readSource) {words with live := scoredPathTallies source++scoredPathFieldEnd::word})
      (scoredPathCfg (some .readFuel) {words with live := word,current := scoredPathFieldEnd::(scoredPathTallies source++words.current)})
      (source+1) := by
  induction source generalizing words with
  | zero => exact scoredPathOne (scoredPathSourceStep true word words)
  | succ source ih =>
    have first := scoredPathOne (scoredPathSourceStep false (scoredPathTallies source++scoredPathFieldEnd::word) words)
    have remainder := ih {words with current := scoredPathTally::words.current}
    have all := scoredPathThen first remainder
    have counts : scoredPathTallies source++scoredPathTally::words.current = scoredPathTallies (source+1)++words.current := by
      simp only [scoredPathTallies,List.replicate_succ',List.append_assoc,List.singleton_append]
    dsimp only at all
    rw [counts] at all
    simpa only [List.replicate_succ,List.cons_append,Nat.add_comm,Bool.false_eq_true,ite_false] using all

private theorem scoredPathFuelMore (word : List ScoredPathSymbol) (words : ScoredPathWords) :
    steinerUnaryScoredPathMachine.step (scoredPathCfg (some .readFuel) {words with live := scoredPathTally::word}) =
      some (scoredPathCfg (some .readFuel) {words with live := word,fuel := scoredPathTally::words.fuel}) := by
  change some (⟨some .readFuel,scoredPathInitial,Function.update (Function.update
    (scoredPathTapes {words with live := scoredPathTally::word}) (scoredPathSlot .live) word)
      (scoredPathSlot .fuel) (scoredPathTally::words.fuel)⟩ : steinerUnaryScoredPathMachine.Cfg) = _
  rw [scoredPathWrite,scoredPathWrite]
  rfl

private theorem scoredPathFuelLast (word : List ScoredPathSymbol) (words : ScoredPathWords) :
    steinerUnaryScoredPathMachine.step (scoredPathCfg (some .readFuel) {words with live := scoredPathFieldEnd::word}) =
      some (scoredPathCfg (some (.move .archiveScores)) {words with live := word}) := by
  change some (⟨some (.move .archiveScores),scoredPathInitial,Function.update
    (scoredPathTapes {words with live := scoredPathFieldEnd::word}) (scoredPathSlot .live) word⟩ :
      steinerUnaryScoredPathMachine.Cfg) = _
  rw [scoredPathWrite]
  rfl

private def scoredPathReadFuel (amount : ℕ) (word : List ScoredPathSymbol) (words : ScoredPathWords) :
    ScoredPathRun (scoredPathCfg (some .readFuel) {words with live := scoredPathTallies amount++scoredPathFieldEnd::word})
      (scoredPathCfg (some (.move .archiveScores)) {words with live := word,fuel := scoredPathTallies amount++words.fuel})
      (amount+1) := by
  induction amount generalizing words with
  | zero => exact scoredPathOne (scoredPathFuelLast word words)
  | succ amount ih =>
    have first := scoredPathOne (scoredPathFuelMore (scoredPathTallies amount++scoredPathFieldEnd::word) words)
    have all := scoredPathThen first (ih {words with fuel := scoredPathTally::words.fuel})
    have counts : scoredPathTallies amount++scoredPathTally::words.fuel = scoredPathTallies (amount+1)++words.fuel := by
      simp only [scoredPathTallies,List.replicate_succ',List.append_assoc,List.singleton_append]
    dsimp only at all
    rw [counts] at all
    simpa only [List.replicate_succ,List.cons_append,Nat.add_comm] using all

private theorem scoredPathChooseMore (fuel : ℕ) (words : ScoredPathWords) :
    steinerUnaryScoredPathMachine.step (scoredPathCfg (some .choose) {words with fuel := scoredPathTallies (fuel+1)}) =
      some (scoredPathCfg (some (.move .copyScores)) {words with fuel := scoredPathTallies fuel}) := by
  change some (⟨some (.move .copyScores),scoredPathInitial,Function.update
    (scoredPathTapes {words with fuel := scoredPathTallies (fuel+1)}) (scoredPathSlot .fuel) (scoredPathTallies fuel)⟩ :
      steinerUnaryScoredPathMachine.Cfg) = _
  rw [scoredPathWrite]
  rfl

private theorem scoredPathChooseLast (words : ScoredPathWords) :
    steinerUnaryScoredPathMachine.step (scoredPathCfg (some .choose) {words with fuel := []}) =
      some (scoredPathCfg (some (.move (.clearScores true))) {words with fuel := []}) := by
  change some (⟨some (.move (.clearScores true)),scoredPathInitial,
    Function.update (scoredPathTapes {words with fuel := []}) (scoredPathSlot .fuel) []⟩ :
      steinerUnaryScoredPathMachine.Cfg) = _
  rw [scoredPathWrite]
  rfl

private theorem scoredPathInspect (result : Option ℕ) (words : ScoredPathWords) :
    steinerUnaryScoredPathMachine.step (scoredPathCfg (some .inspect) {words with result := scoredPathValue result}) =
      some (scoredPathCfg (some (if result.isSome then .move .saveDestination else .move (.clearScores false)))
        {words with result := scoredPathValue result}) := by
  cases result with
  | none => rfl
  | some x => cases x <;> rfl

private theorem scoredPathInit (word : List ScoredPathSymbol) :
    initList steinerUnaryScoredPathMachine word = scoredPathCfg (some .readSource) {live := word} := by
  apply congrArg (fun stk : Fin 10 → List ScoredPathSymbol =>
    (⟨some .readSource,scoredPathInitial,stk⟩ : steinerUnaryScoredPathMachine.Cfg))
  funext i
  simp [steinerUnaryScoredPathMachine,scoredPathTapes]

private theorem scoredPathHalt (word : List ScoredPathSymbol) :
    haltList steinerUnaryScoredPathMachine word = scoredPathCfg none {live := word} := by
  apply congrArg (fun stk : Fin 10 → List ScoredPathSymbol =>
    (⟨none,scoredPathInitial,stk⟩ : steinerUnaryScoredPathMachine.Cfg))
  funext i
  simp [steinerUnaryScoredPathMachine,scoredPathTapes]

private def scoredPathPassive (words : ScoredPathWords) : ScoredPathWords := {words with live := [],result := []}

private noncomputable def scoredPathMounted (words : ScoredPathWords) (c : ScoredPathChild.Cfg) :
    steinerUnaryScoredPathMachine.Cfg :=
  StackIndexEmbedding.configuration scoredPathSlots (scoredPathTapes (scoredPathPassive words))
    (scoredPathTag.returningConfiguration .inspect c)

private theorem scoredPathMountedStep (words : ScoredPathWords) {a b : ScoredPathChild.Cfg}
    (move : ScoredPathChild.step a = some b) :
    steinerUnaryScoredPathMachine.step (scoredPathMounted words a) = some (scoredPathMounted words b) := by
  have tagged := scoredPathTag.step_embedded_return .inspect (base := ScoredPathChild.m)
    (host := scoredPathPickCode) (fun _ => rfl) move
  have embedded := StackIndexEmbedding.step_on scoredPathSlots (base := scoredPathPickCode)
    (scoredPathTapes (scoredPathPassive words)) (scoredPathTag.returningConfiguration .inspect a)
  rw [tagged] at embedded
  rcases a with ⟨label,r,tapes⟩
  cases label with
  | none => contradiction
  | some _ => exact embedded

private theorem scoredPathMountedTapes (port : Fin 5) (word : List ScoredPathSymbol) (words : ScoredPathWords)
    (active : Fin 5 → List ScoredPathSymbol) (shape : ∀ i, active i = if i = port then word else []) :
    let passive := scoredPathTapes (scoredPathPassive words)
    StackIndexEmbedding.tapesAt scoredPathSlots active passive =
      Function.update passive (scoredPathSlots port) word := by
  dsimp only
  funext i
  by_cases used : ∃ j, scoredPathSlots j = i
  · obtain ⟨j,rfl⟩ := used
    rw [StackIndexEmbedding.tapesAt_image,shape]
    by_cases equal : j = port
    · subst j; simp
    · rw [Function.update_of_ne (scoredPathSlots.injective.ne equal),ite_eq_right equal]
      fin_cases j <;> rfl
  · have outside : ∀ j, scoredPathSlots j ≠ i := fun j eq => used ⟨j,eq⟩
    rw [StackIndexEmbedding.tapesAt_extra _ _ _ outside,Function.update_of_ne (outside port).symm]

private theorem scoredPathMountedInit (words : ScoredPathWords) (word : List ScoredPathSymbol) :
    scoredPathMounted words (initList ScoredPathChild word) =
      scoredPathCfg (some scoredPathStart) {scoredPathPassive words with live := word} := by
  apply congrArg (fun stk : Fin 10 → List ScoredPathSymbol =>
    (⟨some scoredPathStart,scoredPathInitial,stk⟩ : steinerUnaryScoredPathMachine.Cfg))
  refine (scoredPathMountedTapes 0 word words _ ?_).trans (scoredPathWrite (scoredPathPassive words) .live word)
  intro i
  change ((initList ScoredPathChild word).stk i).map id = _
  rw [List.map_id]
  rfl

private theorem scoredPathMountedHalt (words : ScoredPathWords) (word : List ScoredPathSymbol) :
    scoredPathMounted words (haltList ScoredPathChild word) =
      scoredPathCfg (some .inspect) {scoredPathPassive words with result := word} := by
  apply congrArg (fun stk : Fin 10 → List ScoredPathSymbol =>
    (⟨some .inspect,scoredPathInitial,stk⟩ : steinerUnaryScoredPathMachine.Cfg))
  refine (scoredPathMountedTapes 4 word words _ ?_).trans (scoredPathWrite (scoredPathPassive words) .result word)
  intro i
  change ((haltList ScoredPathChild word).stk i).map id = _
  rw [List.map_id]
  rfl

private noncomputable def scoredPathChildRun (words : ScoredPathWords)
    {input output : List ScoredPathSymbol} {time : ℕ}
    (run : TM2OutputsInTime ScoredPathChild input (some output) time) :
    ScoredPathRun (scoredPathCfg (some scoredPathStart) {scoredPathPassive words with live := input})
      (scoredPathCfg (some .inspect) {scoredPathPassive words with result := output}) time := by
  have trace := iterate_map_some (base := ScoredPathChild.step) (scoredPathMounted words)
    (fun move => scoredPathMountedStep words move) run.steps run.evals_in_steps
  change _ = some (scoredPathMounted words (haltList ScoredPathChild output)) at trace
  rw [scoredPathMountedInit,scoredPathMountedHalt] at trace
  exact ⟨⟨run.steps,trace⟩,run.steps_le_m⟩

private def scoredPathReady (table : List ScoredPathSymbol) (source fuel : ℕ)
    (path : List ScoredPathSymbol) : ScoredPathWords :=
  {fuel := scoredPathTallies fuel,table := table.reverse,current := (scoredPathField source).reverse,path := path}

private def scoredPathStartRun {N : ℕ} (rows : SteinerArcSeedPairRequest N) (source fuel : ℕ) :
    let input := encodeSteinerUnaryScoredPathInput rows source fuel
    ScoredPathRun (initList steinerUnaryScoredPathMachine input)
      (scoredPathCfg (some .choose) (scoredPathReady (scoredPathTable rows) source fuel [])) (input.length+1) := by
  let table := scoredPathTable rows
  let node := scoredPathField source
  have loadSource := scoredPathReadSource source (scoredPathField fuel++table) {}
  have loadFuel := scoredPathReadFuel fuel table {current := node.reverse}
  have archive := scoredPathMove .archiveScores table {current := node.reverse,fuel := scoredPathTallies fuel}
  simp only [scoredPathFieldPrepend,List.append_nil,← scoredPathFieldReverse] at loadSource loadFuel
  simp only [scoredPathMoveFrom,scoredPathMoveTo,scoredPathReturnLabel,scoredPathFinalWords,scoredPathReturnPrefix,
    Option.elim_none,scoredPathPut,scoredPathGet,scoredPathPrepend,List.foldl_cons,List.foldl_nil,List.append_nil] at archive
  have all := scoredPathThen (scoredPathThen loadSource loadFuel) archive
  change ScoredPathRun (initList steinerUnaryScoredPathMachine (encodeSteinerUnaryScoredPathInput rows source fuel))
    (scoredPathCfg (some .choose) (scoredPathReady table source fuel [])) _
  rw [scoredPathInit]
  simp only [encodeSteinerUnaryScoredPathInput,List.append_assoc]
  apply scoredPathWithin all
  change source+1+(fuel+1)+(table.length+1) ≤
    (scoredPathField source++(scoredPathField fuel++table)).length+1
  simp only [List.length_append,scoredPathFieldLength]
  omega

private def scoredPathQueryBound (S R F : ℕ) : ℕ := 2*S+2*R+2*F+7+4*(S+R+F+1)

private noncomputable def scoredPathQuery {N : ℕ} (rows : SteinerArcSeedPairRequest N) (source remaining : ℕ)
    (path : List ScoredPathSymbol) :
    let table := scoredPathTable rows
    let current := scoredPathField source
    let selected := steinerScoredNext rows source remaining
    ScoredPathRun (scoredPathCfg (some .choose) (scoredPathReady table source (remaining+1) path))
      (scoredPathCfg (some .inspect) {fuel := scoredPathTallies remaining,table := table.reverse,path := current.reverse++path,result := scoredPathValue selected})
      (scoredPathQueryBound table.length current.length remaining) := by
  let A := scoredPathTable rows
  let S := scoredPathField source
  let F := scoredPathTallies remaining
  let P := S.reverse++path
  let W := scoredPathReady A source remaining path
  let output := scoredPathValue (steinerScoredNext rows source remaining)
  have choose := scoredPathOne (scoredPathChooseMore remaining W)
  have copyTable := scoredPathMove .copyScores A.reverse W
  have rebuildTable := scoredPathMove .restoreScores A {W with live := A,table := []}
  have copyFuel := scoredPathMove .copyFuel F {W with live := scoredPathFieldEnd::A}
  have rebuildFuel := scoredPathMove .restoreFuel F {W with live := F++scoredPathFieldEnd::A,fuel := []}
  have copySource := scoredPathMove .copySource S.reverse {W with live := F++scoredPathFieldEnd::A}
  have saveSource := scoredPathMove .saveSource S {W with live := S++(F++scoredPathFieldEnd::A),current := []}
  simp only [W,scoredPathReady,scoredPathMoveFrom,scoredPathMoveTo,scoredPathReturnLabel,scoredPathFinalWords,
    scoredPathReturnPrefix,Option.elim_none,Option.elim_some,scoredPathPut,scoredPathGet,scoredPathPrepend,
    List.foldl_cons,List.foldl_nil,List.append_nil,List.reverse_reverse,List.length_reverse] at choose copyTable rebuildTable copyFuel rebuildFuel copySource saveSource
  have fuelOrder : F.reverse = F := List.reverse_replicate
  rw [fuelOrder] at copyFuel rebuildFuel
  have native := steinerUnaryDecreasingArcMachine_run rows source remaining []
  have frame : encodeSteinerUnaryDecreasingArcInput rows source remaining [] = S++(F++scoredPathFieldEnd::A) := by
    simp only [encodeSteinerUnaryDecreasingArcInput,A,scoredPathTable,F,S,← scoredPathFieldPrepend]
    rfl
  have child := scoredPathChildRun {fuel := F,table := A.reverse,path := P} native
  rw [frame,← scoredPathValue_next] at child
  have table := scoredPathThen (scoredPathThen choose copyTable) rebuildTable
  have prepared := scoredPathThen (scoredPathThen (scoredPathThen (scoredPathThen table copyFuel) rebuildFuel) copySource) saveSource
  have all := scoredPathThen prepared child
  change ScoredPathRun (scoredPathCfg (some .choose) (scoredPathReady A source (remaining+1) path))
    (scoredPathCfg (some .inspect) {fuel := F,table := A.reverse,path := P,result := output}) _
  apply scoredPathWithin all
  change 1+(A.length+1)+(A.length+1)+(F.length+1)+(F.length+1)+(S.length+1)+(S.length+1)+
    4*(S++(F++scoredPathFieldEnd::A)).length ≤ scoredPathQueryBound A.length S.length remaining
  simp only [scoredPathQueryBound,F,List.length_replicate,List.length_append,List.length_cons]
  omega

private theorem scoredPathValue_size {N : ℕ} (rows : SteinerArcSeedPairRequest N) (source remaining : ℕ) :
    (scoredPathValue (steinerScoredNext rows source remaining)).length ≤ (scoredPathTable rows).length := by
  induction rows with
  | nil => simp [steinerScoredNext,scoredPathValue]
  | cons row rows ih =>
    rcases row with ⟨⟨u,v⟩,⟨value,rejections⟩⟩
    unfold steinerScoredNext
    rw [List.find?_cons]
    dsimp only
    by_cases accepted : source = u ∧ value.val = remaining
    · rw [decide_eq_true accepted]
      simp only [scoredPathValue,Option.map_some,scoredPathTable,encodeSteinerUnaryDecreasingArcRows_cons,
        List.length_append,List.length_replicate,List.length_cons]
      omega
    · rw [decide_eq_false accepted]
      apply ih.trans
      simp only [scoredPathTable,encodeSteinerUnaryDecreasingArcRows_cons,
        List.length_append,List.length_replicate,List.length_cons]
      omega

private def scoredPathWord (path : List (ℕ × ℕ)) : List ScoredPathSymbol :=
  (encodeSteinerUnaryArcRows path).map steinerGraphSeedWordSymbol

private theorem scoredPathWord_cons (u v : ℕ) (path : List (ℕ × ℕ)) :
    scoredPathWord ((u,v)::path) = scoredPathField u++scoredPathField v++scoredPathWord path := by
  simp only [scoredPathWord,encodeSteinerUnaryArcRows_cons,List.map_append,List.map_replicate,List.map_cons,
    scoredPathField,scoredPathTallies,scoredPathFieldEnd,scoredPathTally,List.append_assoc,List.cons_append]
  rfl

private def scoredPathOutputWithPrefix (archive : List ScoredPathSymbol) :
    Option (List (ℕ × ℕ)) → List ScoredPathSymbol
  | none => []
  | some path => scoredPathSuccess::(archive.reverse++scoredPathWord path)

private theorem scoredPathOutput_start (path : Option (List (ℕ × ℕ))) :
    scoredPathOutputWithPrefix [] path = encodeSteinerUnaryScoredPathAnswer path := by
  cases path <;> rfl

private def scoredPathCleanup (success : Bool) (table current fuel path : List ScoredPathSymbol) :
    ScoredPathRun
      (scoredPathCfg (some (.move (.clearScores success))) {table := table,current := current,fuel := fuel,path := path})
      (scoredPathCfg none {live := if success then scoredPathSuccess::path.reverse else []})
      (table.length+current.length+fuel.length+path.length+4) := by
  have scores := scoredPathMove (.clearScores success) table {current := current,fuel := fuel,path := path}
  have source := scoredPathMove (.clearSource success) current {fuel := fuel,path := path}
  have counter := scoredPathMove (.clearFuel success) fuel {path := path}
  have output := scoredPathMove (.finish success) path {}
  cases success <;>
    simp only [scoredPathMoveFrom,scoredPathMoveTo,scoredPathReturnLabel,scoredPathReturnPrefix,scoredPathFinalWords,
      Option.elim_none,Option.elim_some,scoredPathPut,scoredPathGet,scoredPathPrepend,List.foldl_cons,List.foldl_nil,
      List.append_nil] at scores source counter output <;>
    simp only [Bool.false_eq_true,ite_false,ite_true] <;>
    apply scoredPathWithin (scoredPathThen (scoredPathThen (scoredPathThen scores source) counter) output) <;>
    omega

private noncomputable def scoredPathLoop {N : ℕ} (rows : SteinerArcSeedPairRequest N)
    (fuel source X : ℕ) (archive : List ScoredPathSymbol)
    (tableFits : (scoredPathTable rows).length ≤ X) (sourceFits : (scoredPathField source).length ≤ X)
    (fuelFits : fuel ≤ X) :
    ScoredPathRun (scoredPathCfg (some .choose) (scoredPathReady (scoredPathTable rows) source fuel archive))
      (scoredPathCfg none {live := scoredPathOutputWithPrefix archive (steinerPathFromScores rows fuel source)})
      (fuel*(25*X+20)+(4*X+10)+archive.length) := by
  let A := scoredPathTable rows
  change A.length ≤ X at tableFits
  induction fuel generalizing source archive with
  | zero =>
    have choose := scoredPathOne (scoredPathChooseLast (scoredPathReady A source 0 archive))
    have cleanup := scoredPathCleanup true A.reverse (scoredPathField source).reverse [] archive
    have all := scoredPathThen choose cleanup
    have empty : scoredPathWord [] = [] := rfl
    simp only [ite_true] at all
    simp only [steinerPathFromScores,scoredPathOutputWithPrefix,empty,List.append_nil]
    apply scoredPathWithin all
    simp only [List.length_reverse,List.length_nil,Nat.zero_mul,Nat.zero_add]
    omega
  | succ remaining ih =>
    let S := scoredPathField source
    change S.length ≤ X at sourceFits
    let P := S.reverse++archive
    let W : ScoredPathWords := {fuel := scoredPathTallies remaining,table := A.reverse,path := P}
    have query := scoredPathQuery rows source remaining archive
    have queryBudget : scoredPathQueryBound A.length S.length remaining ≤ 18*X+11 := by
      unfold scoredPathQueryBound
      omega
    have sized := scoredPathValue_size rows source remaining
    cases selected : steinerScoredNext rows source remaining with
    | none =>
      rw [selected] at query
      have inspect := scoredPathOne (scoredPathInspect none W)
      have cleanup := scoredPathCleanup false A.reverse [] (scoredPathTallies remaining) P
      have all := scoredPathThen (scoredPathThen query inspect) cleanup
      simp only [steinerPathFromScores,selected,Option.bind_none,scoredPathOutputWithPrefix]
      apply scoredPathWithin all
      change scoredPathQueryBound A.length S.length remaining+1+
        (A.reverse.length+[].length+(scoredPathTallies remaining).length+P.length+4) ≤ _
      simp only [List.length_reverse,List.length_nil,scoredPathTallies,List.length_replicate,P,List.length_append,
        Nat.succ_mul]
      omega
    | some next =>
      rw [selected] at query sized
      have nextFits : (scoredPathField next).length ≤ X := sized.trans tableFits
      have inspect := scoredPathOne (scoredPathInspect (some next) W)
      have save := scoredPathMove .saveDestination (scoredPathField next) W
      simp only [W,scoredPathMoveFrom,scoredPathMoveTo,scoredPathReturnLabel,scoredPathReturnPrefix,scoredPathFinalWords,
        Option.elim_none,scoredPathPut,scoredPathGet,scoredPathPrepend,List.foldl_cons,List.foldl_nil,List.append_nil] at save
      have tail := ih next ((scoredPathField next).reverse++P) nextFits (by omega)
      have all := scoredPathThen (scoredPathThen (scoredPathThen query inspect) save) tail
      have encoded : scoredPathOutputWithPrefix ((scoredPathField next).reverse++P)
          (steinerPathFromScores rows remaining next) =
          scoredPathOutputWithPrefix archive (steinerPathFromScores rows (remaining+1) source) := by
        rw [steinerPathFromScores,selected]
        simp only [Option.bind_some]
        cases steinerPathFromScores rows remaining next with
        | none => simp only [Option.map_none,scoredPathOutputWithPrefix]
        | some path =>
          simp only [Option.map_some,scoredPathOutputWithPrefix,P,S,List.reverse_append,List.reverse_reverse,
            scoredPathWord_cons,List.append_assoc]
      rw [encoded] at all
      apply scoredPathWithin all
      change scoredPathQueryBound A.length S.length remaining+1+((scoredPathField next).length+1)+
        (remaining*(25*X+20)+(4*X+10)+((scoredPathField next).reverse++P).length) ≤ _
      simp only [P,List.length_append,List.length_reverse,Nat.succ_mul]
      omega

/-- The polynomial charges all reads, table copies, selections, and output writes. -/
def steinerUnaryScoredPathTime (size : ℕ) : ℕ := size*(25*size+20)+5*size+11

theorem steinerUnaryScoredPathTime_monotone : Monotone steinerUnaryScoredPathTime := by
  intro x y bound
  unfold steinerUnaryScoredPathTime
  gcongr

/-- Run the first-decreasing-arc loop on a prepared scored table. -/
noncomputable def steinerUnaryScoredPathMachine_run {N : ℕ} (rows : SteinerArcSeedPairRequest N) (source distance : ℕ) :
    let input := encodeSteinerUnaryScoredPathInput rows source distance
    TM2OutputsInTime steinerUnaryScoredPathMachine input
      (some (encodeSteinerUnaryScoredPathAnswer (steinerPathFromScores rows distance source)))
      (steinerUnaryScoredPathTime input.length) := by
  let input := encodeSteinerUnaryScoredPathInput rows source distance
  let X := input.length
  have inputSize : X = (scoredPathField source).length+(distance+1)+(scoredPathTable rows).length := by
    simp only [X,input,encodeSteinerUnaryScoredPathInput,List.length_append,scoredPathFieldLength distance]
  have tableFits : (scoredPathTable rows).length ≤ X := by omega
  have sourceFits : (scoredPathField source).length ≤ X := by omega
  have fuelFits : distance ≤ X := by omega
  have loop := scoredPathLoop rows distance source X [] tableFits sourceFits fuelFits
  have all := scoredPathThen (scoredPathStartRun rows source distance) loop
  rw [scoredPathOutput_start,← scoredPathHalt] at all
  change ScoredPathRun (initList steinerUnaryScoredPathMachine input)
    (haltList steinerUnaryScoredPathMachine (encodeSteinerUnaryScoredPathAnswer (steinerPathFromScores rows distance source)))
    (X+1+(distance*(25*X+20)+(4*X+10)+0)) at all
  have work : distance*(25*X+20) ≤ X*(25*X+20) := Nat.mul_le_mul_right _ fuelFits
  change TM2OutputsInTime steinerUnaryScoredPathMachine input
    (some (encodeSteinerUnaryScoredPathAnswer (steinerPathFromScores rows distance source))) (steinerUnaryScoredPathTime X)
  exact scoredPathWithin all (by unfold steinerUnaryScoredPathTime; omega)

/-- Exact graph scores and distance give the encoded shortest path, the empty
diagonal path, or the unreachable answer for every source and target. -/
noncomputable def steinerUnaryScoredPathMachine_graph {n : ℕ} (arcs : List (Fin n × Fin n)) (source target : Fin n) :
    let input := encodeSteinerUnaryScoredPathInput (steinerUnaryDecreasingArcRows arcs.toFinset arcs target)
      source.val (hops arcs.toFinset source target)
    TM2OutputsInTime steinerUnaryScoredPathMachine input
      (some (encodeSteinerUnaryScoredPathAnswer
        ((steinerShortestPathFromHopColumn arcs (fun v => hops arcs.toFinset v target) source target).map
          (List.map steinerUnaryArcValues)))) (steinerUnaryScoredPathTime input.length) := by
  simpa only [steinerPathFromScores_hops] using
    steinerUnaryScoredPathMachine_run (steinerUnaryDecreasingArcRows arcs.toFinset arcs target)
      source.val (hops arcs.toFinset source target)

/-- The native scorer-based shortest-path loop is quadratic in its prepared input length. -/
noncomputable def steinerUnaryScoredPathMachine_polytime (N : ℕ) :
    TM2ComputableInPolyTime
      (fun input : SteinerArcSeedPairRequest N × ℕ × ℕ => encodeSteinerUnaryScoredPathInput input.1 input.2.1 input.2.2)
      id (fun input => encodeSteinerUnaryScoredPathAnswer (steinerPathFromScores input.1 input.2.2 input.2.1)) where
  tm := steinerUnaryScoredPathMachine
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time := Polynomial.X*(Polynomial.C 25*Polynomial.X+Polynomial.C 20)+Polynomial.C 5*Polynomial.X+Polynomial.C 11
  outputsFun input := by
    simpa only [Equiv.refl,List.map_id_fun,id_eq,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,
      Polynomial.eval_X,steinerUnaryScoredPathTime] using
      steinerUnaryScoredPathMachine_run input.1 input.2.1 input.2.2

end OnlineReachabilityPreservers
