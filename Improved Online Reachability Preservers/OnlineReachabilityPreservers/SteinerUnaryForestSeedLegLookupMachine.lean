import Mathlib.Data.Fin.VecNotation
import OnlineReachabilityPreservers.SteinerStackMountedReturn
import OnlineReachabilityPreservers.SteinerUnaryForestSeedQueryMachine

/-! Drive the original graph-and-tape reader with positions computed by the native seed query machine. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

abbrev SteinerForestSeedLegLookupSymbol := Unit ⊕ SteinerSeedLowCellLookupSymbol
private abbrev SeedLegSymbol := SteinerForestSeedLegLookupSymbol
private abbrev SeedLegQuery := steinerUnaryForestSeedQueryMachine
private abbrev SeedLegReader (h : ℕ) := steinerUnaryGraphSeedLowCellLookupMachine h
private abbrev SeedLegReaderLabel := (SeedLegReader 0).Λ
private abbrev SeedLegReaderRegister := (SeedLegReader 0).σ

private def seedLegPositions (h : ℕ) (input : SteinerForestSeedQueryInput) : List ℕ :=
  steinerForestSeedPositionBatch (steinerForestSeedBaseValue input.base) input.sideBlock
    (steinerHistoryPrefixRanks input.base.vertices h input.labels)

private def seedLegOuter : SeedLegSymbol := Sum.inl ()
private def seedLegQueryDivider : SeedLegSymbol := Sum.inr steinerSeedLowCellLookupQueryDivider

private def seedLegGraphWord {n : ℕ} (graph : List (Fin n × Fin n)) (tape : List Bool) : List SeedLegSymbol :=
  (encodeSteinerUnaryGraphSeedStart graph tape).map (fun letter => Sum.inr (Sum.inr letter))

/-- The prepared coordinate fields are followed by the original graph and the supplied fair tape. -/
def encodeSteinerUnaryForestSeedLegLookup (h : ℕ) {n : ℕ} (graph : List (Fin n × Fin n)) (tape : List Bool)
    (input : SteinerForestSeedQueryInput) : List SteinerForestSeedLegLookupSymbol :=
  (encodeSteinerUnaryForestSeedQuery h input).map Sum.inr++seedLegOuter::seedLegGraphWord graph tape

/-- Compute the query positions and return the original decoder's corresponding rows and suffix. -/
def steinerUnaryForestSeedLegLookupAnswer (h : ℕ) {n : ℕ} (graph : List (Fin n × Fin n)) (tape : List Bool)
    (input : SteinerForestSeedQueryInput) : List SteinerForestSeedLegLookupSymbol :=
  (steinerUnaryGraphSeedLowCellLookupAnswer h graph tape (seedLegPositions h input)).map Sum.inr

/-- On the exact original dimensions the program reads the gate and every draw on the given history. -/
theorem steinerUnaryForestSeedLegLookupAnswer_original {n : ℕ} (h : ℕ) (graph : List (Fin n × Fin n)) (tape : List Bool)
    (trial : Fin (earlyTrialCount (Fin n) h)) (root : Fin n) (tier : Fin ((forestScale graph.toFinset h).log2+1))
    (side : Bool) (node : HeightNode (Fin n) h) :
    let G := graph.toFinset
    let base : SteinerForestSeedBaseInput := ⟨n,heightLexBlockCount n h,(forestScale G h).log2+1,trial.val,root.val,tier.val⟩
    let input : SteinerForestSeedQueryInput := ⟨base,heightLexBlockCount n h*(if side then 1 else 0),node.val.map Fin.val⟩
    steinerUnaryForestSeedLegLookupAnswer h graph tape input =
      (steinerUnaryGraphSeedLowCellLookupAnswer h graph tape (steinerForestTierSeedPositions h G trial root tier side node)).map Sum.inr := by
  simp only [steinerUnaryForestSeedLegLookupAnswer,seedLegPositions,steinerForestSeedPositionBatch_original]

private instance : Fintype SeedLegQuery.Λ := SeedLegQuery.ΛFin
private instance : Fintype SeedLegQuery.σ := SeedLegQuery.σFin
private instance : Fintype SeedLegReaderLabel := (SeedLegReader 0).ΛFin
private instance : Fintype SeedLegReaderRegister := (SeedLegReader 0).σFin

private inductive SeedLegMove where
  | saveQuery | feedQuery | saveGraph | feedGraph | savePositions | feedPositions
  deriving DecidableEq

private instance : Fintype SeedLegMove where
  elems := {.saveQuery,.feedQuery,.saveGraph,.feedGraph,.savePositions,.feedPositions}
  complete phase := by cases phase <;> decide

private inductive SeedLegLabel where
  | move (phase : SeedLegMove) | query (label : SeedLegQuery.Λ) | read (label : SeedLegReaderLabel) | finish
  deriving Fintype

private abbrev SeedLegRegister := Option SeedLegSymbol × SeedLegQuery.σ × SeedLegReaderRegister
private abbrev SeedLegCode := StackMachineTag.Program (Fin 34) SeedLegSymbol SeedLegLabel SeedLegRegister

private def seedLegRegister (seen : Option SeedLegSymbol) : SeedLegRegister :=
  (seen,SeedLegQuery.initialState,(SeedLegReader 0).initialState)
private def seedLegInitial := seedLegRegister none
private def seedLegQueryLabel : SeedLegLabel := .query SeedLegQuery.main
private def seedLegReaderLabel : SeedLegLabel := .read (SeedLegReader 0).main

private def seedLegQuerySlots : Fin 20 ↪ Fin 34 := Fin.castLEEmb (by decide)
private def seedLegReaderSlots : Fin 32 ↪ Fin 34 := Fin.castLEEmb (by decide)

private def seedLegQueryTag : StackMachineTag SteinerSeedLowCellLookupSymbol SeedLegSymbol SeedLegQuery.Λ SeedLegLabel
    SeedLegQuery.σ SeedLegRegister where
  writeSymbol := Sum.inr
  readSymbol := Sum.getRight?
  writeRegister r := (none,r,(SeedLegReader 0).initialState)
  readRegister r := r.2.1
  writeLabel := .query
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def seedLegReaderTag : StackMachineTag SteinerSeedLowCellLookupSymbol SeedLegSymbol SeedLegReaderLabel SeedLegLabel
    SeedLegReaderRegister SeedLegRegister where
  writeSymbol := Sum.inr
  readSymbol := Sum.getRight?
  writeRegister r := (none,SeedLegQuery.initialState,r)
  readRegister r := r.2.2
  writeLabel := .read
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def seedLegTransfer (source destination : Fin 34) (apart : source ≠ destination) (delimiter : Option SeedLegSymbol)
    (insert : List SeedLegSymbol) (phase : SeedLegMove) (after : SeedLegLabel) :
    StackPrefixMove (Fin 34) SeedLegSymbol SeedLegLabel SeedLegRegister where
  source := source
  destination := destination
  apart := apart
  delimiter := delimiter
  insert := insert
  again := .move phase
  after := some after
  initial := seedLegInitial
  record := seedLegRegister
  read := Prod.fst
  read_record _ := rfl

private def seedLegMove : SeedLegMove → StackPrefixMove (Fin 34) SeedLegSymbol SeedLegLabel SeedLegRegister
  | .saveQuery => seedLegTransfer 32 33 (by decide) (some seedLegOuter) [] .saveQuery (.move .feedQuery)
  | .feedQuery => seedLegTransfer 33 17 (by decide) none [] .feedQuery seedLegQueryLabel
  | .saveGraph => seedLegTransfer 32 33 (by decide) none [] .saveGraph (.move .feedGraph)
  | .feedGraph => seedLegTransfer 33 5 (by decide) none [seedLegQueryDivider] .feedGraph (.move .savePositions)
  | .savePositions => seedLegTransfer 16 33 (by decide) none [] .savePositions (.move .feedPositions)
  | .feedPositions => seedLegTransfer 33 5 (by decide) none [] .feedPositions seedLegReaderLabel

private def seedLegProgram (h : ℕ) : SeedLegLabel → SeedLegCode
  | .move phase => (seedLegMove phase).code
  | .query label => StackIndexEmbedding.statement seedLegQuerySlots
      (seedLegQueryTag.returningStatement (.move .saveGraph) (SeedLegQuery.m label))
  | .read label => StackIndexEmbedding.statement seedLegReaderSlots
      (seedLegReaderTag.returningStatement .finish ((SeedLegReader h).m label))
  | .finish => halt

/-- Compute the native query prefix and run startup and lookup on the original graph and tape. -/
abbrev steinerUnaryForestSeedLegLookupMachine (h : ℕ) : FinTM2 where
  K := Fin 34
  k₀ := 32
  k₁ := 17
  Γ _ := SeedLegSymbol
  Λ := SeedLegLabel
  σ := SeedLegRegister
  m := seedLegProgram h
  main := .move .saveQuery
  initialState := seedLegInitial

private def seedLegTapes (fields : List (Fin 34 × List SeedLegSymbol)) : Fin 34 → List SeedLegSymbol :=
  fields.foldr (fun (slot,word) rest => Function.update rest slot word) (fun _ => [])

private def seedLegCfg (h : ℕ) (label : Option SeedLegLabel) (fields : List (Fin 34 × List SeedLegSymbol)) :
    (steinerUnaryForestSeedLegLookupMachine h).Cfg := ⟨label,seedLegInitial,seedLegTapes fields⟩

private abbrev SeedLegRun {h : ℕ} (a b : (steinerUnaryForestSeedLegLookupMachine h).Cfg) (time : ℕ) :=
  EvalsToInTime (steinerUnaryForestSeedLegLookupMachine h).step a (some b) time

private def seedLegThen {h : ℕ} {a b c : (steinerUnaryForestSeedLegLookupMachine h).Cfg} {x y : ℕ}
    (first : SeedLegRun (h := h) a b x) (last : SeedLegRun (h := h) b c y) : SeedLegRun (h := h) a c (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ first last

private def seedLegMoveAll (h : ℕ) (phase : SeedLegMove) (word : List SeedLegSymbol)
    (before after : List (Fin 34 × List SeedLegSymbol)) (mark : (seedLegMove phase).delimiter = none)
    (input : seedLegTapes before (seedLegMove phase).source = word)
    (ends : (seedLegMove phase).afterTapes word [] (seedLegTapes before) = seedLegTapes after)
    (init : (seedLegMove phase).initial = seedLegInitial) (start : (seedLegMove phase).again = .move phase) :
    SeedLegRun (h := h) (seedLegCfg h (some (.move phase)) before) (seedLegCfg h (seedLegMove phase).after after) (word.length+1) := by
  let part := seedLegMove phase
  have on : seedLegProgram h part.again = part.code := by rw [show part.again = .move phase from start]; rfl
  have run := part.runAll (host := seedLegProgram h) on word (seedLegTapes before) input mark
  rw [show part.afterTapes _ _ _ = _ from ends,show part.initial = _ from init,show part.again = _ from start] at run
  exact run

private def seedLegPreparedQuery (h : ℕ) (input : SteinerForestSeedQueryInput) : List SeedLegSymbol :=
  (encodeSteinerUnaryForestSeedQuery h input).map Sum.inr

private def seedLegNativePositions (h : ℕ) (input : SteinerForestSeedQueryInput) : List SeedLegSymbol :=
  (steinerUnaryForestSeedQueryAnswer h input).map Sum.inr

private def seedLegReaderInput (h : ℕ) {n : ℕ} (graph : List (Fin n × Fin n)) (tape : List Bool)
    (input : SteinerForestSeedQueryInput) : List SteinerSeedLowCellLookupSymbol :=
  encodeSteinerUnaryGraphSeedLowCellLookup graph tape (seedLegPositions h input)

private theorem seedLegReaderInputShape (h : ℕ) {n : ℕ} (graph : List (Fin n × Fin n)) (tape : List Bool)
    (input : SteinerForestSeedQueryInput) : (seedLegReaderInput h graph tape input).map Sum.inr =
      seedLegNativePositions h input++seedLegQueryDivider::seedLegGraphWord graph tape := by
  simp only [seedLegReaderInput,encodeSteinerUnaryGraphSeedLowCellLookup,List.map_append,List.map_cons,List.map_map]
  rfl

private def seedLegPrepare (h : ℕ) (query live : List SeedLegSymbol) (clean : seedLegOuter ∉ query) :
    SeedLegRun (h := h) (seedLegCfg h (some (.move .saveQuery)) [(32,query++seedLegOuter::live)])
      (seedLegCfg h (some seedLegQueryLabel) [(17,query),(32,live)]) (2*query.length+2) := by
  let before : List (Fin 34 × List SeedLegSymbol) := [(32,query++seedLegOuter::live)]
  let saved : List (Fin 34 × List SeedLegSymbol) := [(32,live),(33,query.reverse)]
  let after : List (Fin 34 × List SeedLegSymbol) := [(17,query),(32,live)]
  let part := seedLegMove .saveQuery
  have allowed (symbol : SeedLegSymbol) (member : symbol ∈ query) : part.accept (some symbol) = true := by
    have distinct : symbol ≠ seedLegOuter := fun same => clean (same ▸ member)
    simp [part,seedLegMove,seedLegTransfer,StackPrefixMove.accept,distinct]
  have archive := part.run (host := seedLegProgram h) rfl query (seedLegOuter::live) (seedLegTapes before) rfl allowed rfl
  have exactSaved : part.afterTapes query (seedLegOuter::live) (seedLegTapes before) = seedLegTapes saved := by
    change Function.update (Function.update (seedLegTapes before) (33 : Fin 34) ([]++query.reverse++[])) 32 live = _
    rw [List.nil_append,List.append_nil]
    funext slot; fin_cases slot <;> rfl
  rw [exactSaved] at archive
  have feed := seedLegMoveAll h .feedQuery query.reverse saved after rfl rfl (by
    change Function.update (Function.update (seedLegTapes saved) (17 : Fin 34) ([]++query.reverse.reverse++[])) 33 [] = _
    rw [List.nil_append,List.reverse_reverse,List.append_nil]
    funext slot; fin_cases slot <;> rfl) rfl rfl
  have run := seedLegThen archive feed
  refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
  simp only [List.length_reverse]
  omega

private noncomputable def seedLegRunQuery (h : ℕ) (input : SteinerForestSeedQueryInput) (graphWord : List SeedLegSymbol) :
    let raw := encodeSteinerUnaryForestSeedQuery h input
    SeedLegRun (h := h) (seedLegCfg h (some seedLegQueryLabel) [(17,seedLegPreparedQuery h input),(32,graphWord)])
      (seedLegCfg h (some (.move .saveGraph)) [(16,seedLegNativePositions h input),(32,graphWord)])
      ((steinerUnaryForestSeedQueryClock h).eval raw.length) := by
  let raw := encodeSteinerUnaryForestSeedQuery h input
  let output := steinerUnaryForestSeedQueryAnswer h input
  let passive := seedLegTapes [(32,graphWord)]
  let returned := SeedLegLabel.move SeedLegMove.saveGraph
  have spare (slot : Fin 20) : passive (seedLegQuerySlots slot) = [] := by fin_cases slot <;> rfl
  have entered := StackIndexEmbedding.mountedReturn_mappedSingleton seedLegQuerySlots seedLegQueryTag returned passive spare
    (initList SeedLegQuery raw) 17 raw seedLegQueryLabel seedLegInitial rfl rfl (fun _ => rfl)
  have left := StackIndexEmbedding.mountedReturn_mappedSingleton seedLegQuerySlots seedLegQueryTag returned passive spare
    (haltList SeedLegQuery output) 16 output returned seedLegInitial rfl rfl (fun _ => rfl)
  have child : TM2OutputsInTime SeedLegQuery raw (some output) ((steinerUnaryForestSeedQueryClock h).eval raw.length) :=
    steinerUnaryForestSeedQueryMachine_run h input
  have run := StackIndexEmbedding.mountedReturn_run seedLegQuerySlots seedLegQueryTag returned passive
    (base := SeedLegQuery.m) (host := seedLegProgram h) (fun _ => rfl) child
  rw [entered,left] at run
  exact run

private def seedLegAssemble (h : ℕ) (positions graphWord : List SeedLegSymbol) :
    SeedLegRun (h := h) (seedLegCfg h (some (.move .saveGraph)) [(16,positions),(32,graphWord)])
      (seedLegCfg h (some seedLegReaderLabel) [(5,positions++seedLegQueryDivider::graphWord)])
      (2*(positions.length+graphWord.length)+4) := by
  let before : List (Fin 34 × List SeedLegSymbol) := [(16,positions),(32,graphWord)]
  let savedGraph : List (Fin 34 × List SeedLegSymbol) := [(16,positions),(33,graphWord.reverse)]
  let tail : List SeedLegSymbol := seedLegQueryDivider::graphWord
  let framed : List (Fin 34 × List SeedLegSymbol) := [(5,tail),(16,positions)]
  let savedPositions : List (Fin 34 × List SeedLegSymbol) := [(5,tail),(33,positions.reverse)]
  let ready : List (Fin 34 × List SeedLegSymbol) := [(5,positions++tail)]
  have saveGraph := seedLegMoveAll h .saveGraph graphWord before savedGraph rfl rfl (by
    change Function.update (Function.update (seedLegTapes before) (33 : Fin 34) ([]++graphWord.reverse++[])) 32 [] = _
    rw [List.nil_append,List.append_nil]
    funext slot; fin_cases slot <;> rfl) rfl rfl
  have feedGraph := seedLegMoveAll h .feedGraph graphWord.reverse savedGraph framed rfl rfl (by
    change Function.update (Function.update (seedLegTapes savedGraph) (5 : Fin 34)
      ([seedLegQueryDivider]++graphWord.reverse.reverse++[])) 33 [] = _
    rw [List.reverse_reverse,List.append_nil,List.singleton_append]
    funext slot; fin_cases slot <;> rfl) rfl rfl
  have savePositions := seedLegMoveAll h .savePositions positions framed savedPositions rfl rfl (by
    change Function.update (Function.update (seedLegTapes framed) (33 : Fin 34) ([]++positions.reverse++[])) 16 [] = _
    rw [List.nil_append,List.append_nil]
    funext slot; fin_cases slot <;> rfl) rfl rfl
  have feedPositions := seedLegMoveAll h .feedPositions positions.reverse savedPositions ready rfl rfl (by
    change Function.update (Function.update (seedLegTapes savedPositions) (5 : Fin 34) ([]++positions.reverse.reverse++tail)) 33 [] = _
    rw [List.nil_append,List.reverse_reverse]
    funext slot; fin_cases slot <;> rfl) rfl rfl
  have run := seedLegThen (seedLegThen (seedLegThen saveGraph feedGraph) savePositions) feedPositions
  refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
  simp only [List.length_reverse]
  omega

private noncomputable def seedLegRunReader (h : ℕ) {n : ℕ} (graph : List (Fin n × Fin n)) (tape : List Bool)
    (input : SteinerForestSeedQueryInput) :
    let raw := seedLegReaderInput h graph tape input
    let output := steinerUnaryForestSeedLegLookupAnswer h graph tape input
    SeedLegRun (h := h) (seedLegCfg h (some seedLegReaderLabel) [(5,raw.map Sum.inr)]) (seedLegCfg h none [(17,output)])
      ((steinerUnaryGraphSeedLowCellLookupClock h).eval raw.length+1) := by
  let raw := seedLegReaderInput h graph tape input
  let answer := steinerUnaryGraphSeedLowCellLookupAnswer h graph tape (seedLegPositions h input)
  let output := answer.map (fun letter => (Sum.inr letter : SeedLegSymbol))
  let empty : Fin 34 → List SeedLegSymbol := fun _ => []
  have entered := StackIndexEmbedding.mountedReturn_mappedSingleton seedLegReaderSlots seedLegReaderTag .finish empty
    (fun _ => rfl) (initList (SeedLegReader h) raw) 5 raw seedLegReaderLabel seedLegInitial rfl rfl (fun _ => rfl)
  have left := StackIndexEmbedding.mountedReturn_mappedSingleton seedLegReaderSlots seedLegReaderTag .finish empty
    (fun _ => rfl) (haltList (SeedLegReader h) answer) 17 answer .finish seedLegInitial rfl rfl (fun _ => rfl)
  have child : TM2OutputsInTime (SeedLegReader h) raw (some answer) ((steinerUnaryGraphSeedLowCellLookupClock h).eval raw.length) :=
    steinerUnaryGraphSeedLowCellLookupMachine_run h graph tape (seedLegPositions h input)
  have run := StackIndexEmbedding.mountedReturn_run seedLegReaderSlots seedLegReaderTag .finish empty
    (base := (SeedLegReader h).m) (host := seedLegProgram h) (fun _ => rfl) child
  rw [entered,left] at run
  have finished : SeedLegRun (h := h) (seedLegCfg h (some .finish) [(17,output)]) (seedLegCfg h none [(17,output)]) 1 := ⟨⟨1,rfl⟩,le_rfl⟩
  exact seedLegThen run finished

private theorem seedLegPolyMono (p : Polynomial ℕ) : Monotone p.eval := by
  intro small big order
  change p.eval small ≤ p.eval big
  rw [Polynomial.eval_eq_sum_range,Polynomial.eval_eq_sum_range]
  exact Finset.sum_le_sum (fun _ _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left order _))

private theorem seedLegInputLength (h : ℕ) {n : ℕ} (graph : List (Fin n × Fin n)) (tape : List Bool)
    (input : SteinerForestSeedQueryInput) : (encodeSteinerUnaryForestSeedLegLookup h graph tape input).length =
      (encodeSteinerUnaryForestSeedQuery h input).length+(seedLegGraphWord graph tape).length+1 := by
  simp only [encodeSteinerUnaryForestSeedLegLookup,List.length_append,List.length_cons,List.length_map]
  omega

private theorem seedLegPositionsLength (h : ℕ) {n : ℕ} (graph : List (Fin n × Fin n)) (tape : List Bool)
    (input : SteinerForestSeedQueryInput) : (seedLegNativePositions h input).length ≤
      (steinerUnaryForestSeedQueryFrame h).eval (encodeSteinerUnaryForestSeedLegLookup h graph tape input).length := by
  have shape := seedLegInputLength h graph tape input
  simp only [seedLegNativePositions,List.length_map]
  exact (steinerUnaryForestSeedQueryAnswer_length_le h input).trans (seedLegPolyMono _ (by omega))

/-- The original graph and tape are joined with a polynomial-size native address prefix. -/
noncomputable def steinerUnaryForestSeedLegLookupInputFrame (h : ℕ) : Polynomial ℕ :=
  steinerUnaryForestSeedQueryFrame h+Polynomial.X

private theorem seedLegReaderInputLength (h : ℕ) {n : ℕ} (graph : List (Fin n × Fin n)) (tape : List Bool)
    (input : SteinerForestSeedQueryInput) : (seedLegReaderInput h graph tape input).length ≤
      (steinerUnaryForestSeedLegLookupInputFrame h).eval (encodeSteinerUnaryForestSeedLegLookup h graph tape input).length := by
  let X := (encodeSteinerUnaryForestSeedLegLookup h graph tape input).length
  have shape : X = (encodeSteinerUnaryForestSeedQuery h input).length+(seedLegGraphWord graph tape).length+1 :=
    seedLegInputLength h graph tape input
  have positions : (seedLegNativePositions h input).length ≤ (steinerUnaryForestSeedQueryFrame h).eval X :=
    seedLegPositionsLength h graph tape input
  have prepared := congrArg List.length (seedLegReaderInputShape h graph tape input)
  simp only [List.length_map,List.length_append,List.length_cons] at prepared
  change _ ≤ (steinerUnaryForestSeedLegLookupInputFrame h).eval X
  simp only [steinerUnaryForestSeedLegLookupInputFrame,Polynomial.eval_add,Polynomial.eval_X]
  omega

/-- The combined clock charges the native query, original seed startup, lookup, and both frame transfers. -/
noncomputable def steinerUnaryForestSeedLegLookupClock (h : ℕ) : Polynomial ℕ :=
  steinerUnaryForestSeedQueryClock h+
    (steinerUnaryGraphSeedLowCellLookupClock h).comp (steinerUnaryForestSeedLegLookupInputFrame h)+
    Polynomial.C 2*(steinerUnaryForestSeedLegLookupInputFrame h)+Polynomial.C 7

/-- Calculate the address prefix and read the corresponding cells from the original input. -/
noncomputable def steinerUnaryForestSeedLegLookupMachine_run (h : ℕ) {n : ℕ} (graph : List (Fin n × Fin n))
    (tape : List Bool) (input : SteinerForestSeedQueryInput) :
    let raw := encodeSteinerUnaryForestSeedLegLookup h graph tape input
    TM2OutputsInTime (steinerUnaryForestSeedLegLookupMachine h) raw (some (steinerUnaryForestSeedLegLookupAnswer h graph tape input))
      ((steinerUnaryForestSeedLegLookupClock h).eval raw.length) := by
  let raw := encodeSteinerUnaryForestSeedLegLookup h graph tape input
  let output := steinerUnaryForestSeedLegLookupAnswer h graph tape input
  let X := raw.length
  let query := seedLegPreparedQuery h input
  let graphWord := seedLegGraphWord graph tape
  let addresses := seedLegNativePositions h input
  let ready := seedLegReaderInput h graph tape input
  have clean : seedLegOuter ∉ query := by
    intro present
    obtain ⟨byte,_,same⟩ := List.mem_map.mp present
    cases same
  have prepare := seedLegPrepare h query graphWord clean
  have computed := seedLegRunQuery h input graphWord
  have assemble := seedLegAssemble h addresses graphWord
  rw [show addresses++seedLegQueryDivider::graphWord = ready.map Sum.inr from (seedLegReaderInputShape h graph tape input).symm] at assemble
  have lookup := seedLegRunReader h graph tape input
  have run := seedLegThen (seedLegThen (seedLegThen prepare computed) assemble) lookup
  have started : seedLegCfg h (some (.move .saveQuery)) [(32,raw)] = initList (steinerUnaryForestSeedLegLookupMachine h) raw := by
    apply congrArg (TM2.Cfg.mk (some (SeedLegLabel.move .saveQuery)) seedLegInitial)
    funext slot; fin_cases slot <;> rfl
  have finished : seedLegCfg h none [(17,output)] = haltList (steinerUnaryForestSeedLegLookupMachine h) output := by
    apply congrArg (TM2.Cfg.mk none seedLegInitial)
    funext slot; fin_cases slot <;> rfl
  change SeedLegRun (h := h) (seedLegCfg h (some (.move .saveQuery)) [(32,raw)]) (seedLegCfg h none [(17,output)]) _ at run
  rw [started,finished] at run
  have tally : X = query.length+graphWord.length+1 := by
    change (encodeSteinerUnaryForestSeedLegLookup h graph tape input).length = _
    rw [seedLegInputLength]
    simp only [query,seedLegPreparedQuery,List.length_map]
    rfl
  have count : (encodeSteinerUnaryForestSeedQuery h input).length = query.length := (List.length_map _).symm
  have qFit : (encodeSteinerUnaryForestSeedQuery h input).length ≤ X := by omega
  have qTime : (steinerUnaryForestSeedQueryClock h).eval (encodeSteinerUnaryForestSeedQuery h input).length ≤
      (steinerUnaryForestSeedQueryClock h).eval X := seedLegPolyMono _ qFit
  have rTime : (steinerUnaryGraphSeedLowCellLookupClock h).eval ready.length ≤
      (steinerUnaryGraphSeedLowCellLookupClock h).eval ((steinerUnaryForestSeedLegLookupInputFrame h).eval X) :=
    seedLegPolyMono _ (seedLegReaderInputLength h graph tape input)
  have aFits : addresses.length ≤ (steinerUnaryForestSeedQueryFrame h).eval X := seedLegPositionsLength h graph tape input
  have frame : (steinerUnaryForestSeedLegLookupInputFrame h).eval X = (steinerUnaryForestSeedQueryFrame h).eval X+X := by
    simp only [steinerUnaryForestSeedLegLookupInputFrame,Polynomial.eval_add,Polynomial.eval_X]
  refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
  change 2*query.length+2+(steinerUnaryForestSeedQueryClock h).eval (encodeSteinerUnaryForestSeedQuery h input).length+
    (2*(addresses.length+graphWord.length)+4)+((steinerUnaryGraphSeedLowCellLookupClock h).eval ready.length+1) ≤
      (steinerUnaryForestSeedLegLookupClock h).eval X
  simp only [steinerUnaryForestSeedLegLookupClock,Polynomial.eval_add,Polynomial.eval_comp,Polynomial.eval_mul,Polynomial.eval_C]
  omega

noncomputable def steinerUnaryForestSeedLegLookupMachine_polytime (h : ℕ) :
    TM2ComputableInPolyTime
      (fun input : Σ n : ℕ, List (Fin n × Fin n) × List Bool × SteinerForestSeedQueryInput =>
        encodeSteinerUnaryForestSeedLegLookup h input.2.1 input.2.2.1 input.2.2.2)
      id (fun input => steinerUnaryForestSeedLegLookupAnswer h input.2.1 input.2.2.1 input.2.2.2) where
  tm := steinerUnaryForestSeedLegLookupMachine h
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time := steinerUnaryForestSeedLegLookupClock h
  outputsFun input := by
    simpa only [Equiv.refl,id_eq,List.map_id_fun] using
      steinerUnaryForestSeedLegLookupMachine_run h input.2.1 input.2.2.1 input.2.2.2

/-- The resulting exact decoder replies and suffix fit a polynomial tape frame at fixed height. -/
noncomputable def steinerUnaryForestSeedLegLookupFrame (h : ℕ) : Polynomial ℕ :=
  (steinerUnaryGraphSeedLowCellLookupFrame h).comp (steinerUnaryForestSeedLegLookupInputFrame h)

theorem steinerUnaryForestSeedLegLookupAnswer_length_le (h : ℕ) {n : ℕ} (graph : List (Fin n × Fin n))
    (tape : List Bool) (input : SteinerForestSeedQueryInput) : (steinerUnaryForestSeedLegLookupAnswer h graph tape input).length ≤
      (steinerUnaryForestSeedLegLookupFrame h).eval (encodeSteinerUnaryForestSeedLegLookup h graph tape input).length := by
  simp only [steinerUnaryForestSeedLegLookupAnswer,List.length_map,steinerUnaryForestSeedLegLookupFrame,Polynomial.eval_comp]
  exact (steinerUnaryGraphSeedLowCellLookupAnswer_length_le h graph tape (seedLegPositions h input)).trans
    (seedLegPolyMono _ (seedLegReaderInputLength h graph tape input))

end OnlineReachabilityPreservers
