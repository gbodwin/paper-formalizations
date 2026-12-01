import OnlineReachabilityPreservers.SteinerUnaryForestRoundingCopyEnumerationMachine
import OnlineReachabilityPreservers.SteinerUnaryIntervalVertexSummaryMachine
import OnlineReachabilityPreservers.SteinerStackMountedReturn

/-! Prepare the exact diagonal rows used by the interval search. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev CandidateRowsSymbol := SteinerGraphSeedStartSymbol
private abbrev CandidateRowsWord := List CandidateRowsSymbol
private abbrev CandidateRowsOrdinal := steinerUnaryRoundingOrdinalMachine
private def candidateRowsTally : CandidateRowsSymbol := steinerGraphSeedWordSymbol (some true)
private def candidateRowsEnd : CandidateRowsSymbol := steinerGraphSeedWordSymbol none
private abbrev candidateRowsTallies (rank : ℕ) : CandidateRowsWord := List.replicate rank candidateRowsTally
private def candidateRowsField (rank : ℕ) : CandidateRowsWord := candidateRowsTallies rank ++ [candidateRowsEnd]

/-- Encode each rank as one unary key in the rank stream. -/
def encodeSteinerUnaryVertexRanks (ranks : List ℕ) : CandidateRowsWord := ranks.flatMap candidateRowsField

/-- Encode each rank as a diagonal candidate for the native interval query. -/
def steinerUnaryVertexRankCandidates (ranks : List ℕ) : CandidateRowsWord :=
  ranks.flatMap fun rank => candidateRowsField rank ++ candidateRowsField rank

/-- Typed vertex lists and their unary ranks give the same diagonal word. -/
theorem steinerUnaryVertexRankCandidates_vertices {n : ℕ} (vertices : List (Fin n)) :
    steinerUnaryVertexRankCandidates (vertices.map Fin.val) = encodeSteinerUnaryIntervalVertexSummary vertices := by
  induction vertices with
  | nil => rfl
  | cons vertex rest previous =>
    rw [List.map_cons,steinerUnaryVertexRankCandidates,List.flatMap_cons,← steinerUnaryVertexRankCandidates,previous]
    unfold encodeSteinerUnaryIntervalVertexSummary
    simp only [encodeSteinerUnaryCutRowStream,List.map_cons,
      show steinerUnaryArcValues (vertex,vertex) = (vertex.val,vertex.val) from rfl,encodeSteinerUnaryArcRows_cons,
      candidateRowsField,candidateRowsEnd,List.map_append,List.map_replicate,List.append_assoc,List.cons_append]
    rfl

/-- The increasing ordinal list encodes exactly the complete native candidate list. -/
theorem steinerUnaryVertexRankCandidates_range (n : ℕ) :
    steinerUnaryVertexRankCandidates (List.range n) = encodeSteinerUnaryIntervalVertexSummary (List.finRange n) := by
  have ranks : (List.finRange n).map Fin.val = List.range n := by
    apply List.ext_getElem
    · simp
    · intro index inside _
      simp [List.getElem_range]
  rw [← ranks,steinerUnaryVertexRankCandidates_vertices]

private instance : DecidableEq CandidateRowsSymbol :=
  inferInstanceAs (DecidableEq (Unit ⊕ (Bool ⊕ (Bool ⊕ Option Bool))))
private instance : Fintype CandidateRowsSymbol := steinerUnaryIntervalVertexSummaryMachine.Γk₀Fin
private instance : Fintype CandidateRowsOrdinal.Λ := CandidateRowsOrdinal.ΛFin

private inductive CandidateRowsLabel where
  | ordinals (state : CandidateRowsOrdinal.Λ)
  | scan
  | duplicate
  | finish
  deriving Fintype

private abbrev CandidateRowsRegister := Option CandidateRowsSymbol × Option (Option Bool)
private def candidateRowsInitial : CandidateRowsRegister := (none,none)
private abbrev CandidateRowsCode := StackMachineTag.Program (Fin 3) CandidateRowsSymbol CandidateRowsLabel CandidateRowsRegister

private def candidateRowsTag : StackMachineTag (Option Bool) CandidateRowsSymbol CandidateRowsOrdinal.Λ CandidateRowsLabel
    (Option (Option Bool)) CandidateRowsRegister where
  writeSymbol := steinerGraphSeedWordSymbol
  readSymbol
    | .inr (.inr (.inr symbol)) => some symbol
    | _ => none
  writeLabel := .ordinals
  writeRegister state := (none,state)
  readRegister := Prod.snd
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def candidateRowsMove (source destination : Fin 3) (apart : source ≠ destination)
    (insert : CandidateRowsWord) (again : CandidateRowsLabel) (after : Option CandidateRowsLabel) :
    StackPrefixMove (Fin 3) CandidateRowsSymbol CandidateRowsLabel CandidateRowsRegister where
  source := source
  destination := destination
  apart := apart
  delimiter := none
  insert := insert
  again := again
  after := after
  initial := candidateRowsInitial
  record seen := (seen,none)
  read := Prod.fst
  read_record _ := rfl

private def candidateRowsDuplicate : StackPrefixMove (Fin 3) CandidateRowsSymbol CandidateRowsLabel CandidateRowsRegister :=
  candidateRowsMove 2 0 (by decide) [candidateRowsEnd] .duplicate (some .scan)
private def candidateRowsFinish : StackPrefixMove (Fin 3) CandidateRowsSymbol CandidateRowsLabel CandidateRowsRegister :=
  candidateRowsMove 0 1 (by decide) [] .finish none

private def candidateRowsNext (label : CandidateRowsLabel) : CandidateRowsCode :=
  load (fun _ => candidateRowsInitial) (goto fun _ => label)

private def candidateRowsSlots : Fin 3 ↪ Fin 3 := Function.Embedding.refl _

private def candidateRowsProgram : CandidateRowsLabel → CandidateRowsCode
  | .ordinals state => StackIndexEmbedding.statement candidateRowsSlots
      (candidateRowsTag.returningStatement .scan (CandidateRowsOrdinal.m state))
  | .scan => pop 1 (fun _ seen => (seen,none)) <|
      branch (fun state => state.1.isSome)
        (branch (fun state => decide (state.1 = some candidateRowsEnd))
          (push 0 (fun _ => candidateRowsEnd) (candidateRowsNext .duplicate))
          (push 0 (fun _ => candidateRowsTally) (push 2 (fun _ => candidateRowsTally) (candidateRowsNext .scan))))
        (candidateRowsNext .finish)
  | .duplicate => candidateRowsDuplicate.code
  | .finish => candidateRowsFinish.code

/-- List the original vertex ranks and form the corresponding diagonal candidates. -/
abbrev steinerUnaryAllVertexCandidatesMachine : FinTM2 where
  K := Fin 3
  k₀ := 0
  k₁ := 1
  Γ _ := CandidateRowsSymbol
  Λ := CandidateRowsLabel
  main := .ordinals CandidateRowsOrdinal.main
  σ := CandidateRowsRegister
  initialState := candidateRowsInitial
  m := candidateRowsProgram

private abbrev CandidateRowsHost := steinerUnaryAllVertexCandidatesMachine

/-- Double each supplied unary vertex row into the two fields of a diagonal. -/
abbrev steinerUnaryVertexRankCandidatesMachine : FinTM2 :=
  { CandidateRowsHost with k₀ := 1, main := .scan }

private def candidateRowsCfg (label : Option CandidateRowsLabel) (reverse source scratch : CandidateRowsWord) : CandidateRowsHost.Cfg :=
  ⟨label,candidateRowsInitial,![reverse,source,scratch]⟩
private abbrev CandidateRowsRun (first last : CandidateRowsHost.Cfg) (ticks : ℕ) :=
  EvalsToInTime CandidateRowsHost.step first (some last) ticks

private def candidateRowsOne {first last : CandidateRowsHost.Cfg} (step : CandidateRowsHost.step first = some last) :
    CandidateRowsRun first last 1 := ⟨⟨1,step⟩,le_rfl⟩

private def candidateRowsThen {first middle last : CandidateRowsHost.Cfg} {x y : ℕ}
    (before : CandidateRowsRun first middle x) (after : CandidateRowsRun middle last y) : CandidateRowsRun first last (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ before after

private theorem candidateRowsScanTally (reverse source scratch : CandidateRowsWord) :
    CandidateRowsHost.step (candidateRowsCfg (some .scan) reverse (candidateRowsTally :: source) scratch) =
      some (candidateRowsCfg (some .scan) (candidateRowsTally :: reverse) source (candidateRowsTally :: scratch)) := by
  change some (TM2.stepAux (candidateRowsProgram .scan) candidateRowsInitial ![reverse,candidateRowsTally :: source,scratch]) = _
  rw [show TM2.stepAux (candidateRowsProgram .scan) candidateRowsInitial ![reverse,candidateRowsTally :: source,scratch] =
      ⟨some .scan,candidateRowsInitial,Function.update (Function.update
        (Function.update ![reverse,candidateRowsTally :: source,scratch] 1 source) 0 (candidateRowsTally :: reverse))
        2 (candidateRowsTally :: scratch)⟩ from rfl]
  apply congrArg some
  apply congrArg (TM2.Cfg.mk (some CandidateRowsLabel.scan) candidateRowsInitial)
  funext port
  fin_cases port <;> rfl

private theorem candidateRowsScanEnd (reverse source scratch : CandidateRowsWord) :
    CandidateRowsHost.step (candidateRowsCfg (some .scan) reverse (candidateRowsEnd :: source) scratch) =
      some (candidateRowsCfg (some .duplicate) (candidateRowsEnd :: reverse) source scratch) := by
  change some (TM2.stepAux (candidateRowsProgram .scan) candidateRowsInitial ![reverse,candidateRowsEnd :: source,scratch]) = _
  rw [show TM2.stepAux (candidateRowsProgram .scan) candidateRowsInitial ![reverse,candidateRowsEnd :: source,scratch] =
      ⟨some .duplicate,candidateRowsInitial,Function.update
        (Function.update ![reverse,candidateRowsEnd :: source,scratch] 1 source) 0 (candidateRowsEnd :: reverse)⟩ from rfl]
  apply congrArg some
  apply congrArg (TM2.Cfg.mk (some CandidateRowsLabel.duplicate) candidateRowsInitial)
  funext port
  fin_cases port <;> rfl

private theorem candidateRowsScanEmpty (reverse : CandidateRowsWord) :
    CandidateRowsHost.step (candidateRowsCfg (some .scan) reverse [] []) =
      some (candidateRowsCfg (some .finish) reverse [] []) := by
  change some (TM2.stepAux (candidateRowsProgram .scan) candidateRowsInitial ![reverse,[],[]]) = _
  rw [show TM2.stepAux (candidateRowsProgram .scan) candidateRowsInitial ![reverse,[],[]] =
      ⟨some .finish,candidateRowsInitial,Function.update ![reverse,[],[]] 1 []⟩ from rfl]
  apply congrArg some
  apply congrArg (TM2.Cfg.mk (some CandidateRowsLabel.finish) candidateRowsInitial)
  funext port
  fin_cases port <;> rfl

private theorem candidateRowsSetFirst (a b c word : CandidateRowsWord) :
    Function.update (![a,b,c] : Fin 3 → CandidateRowsWord) 0 word = ![word,b,c] := by
  funext port
  fin_cases port <;> rfl
private theorem candidateRowsSetSecond (a b c word : CandidateRowsWord) :
    Function.update (![a,b,c] : Fin 3 → CandidateRowsWord) 1 word = ![a,word,c] := by
  funext port
  fin_cases port <;> rfl
private theorem candidateRowsSetThird (a b c word : CandidateRowsWord) :
    Function.update (![a,b,c] : Fin 3 → CandidateRowsWord) 2 word = ![a,b,word] := by
  funext port
  fin_cases port <;> rfl

private theorem candidateRowsReverseField (rank : ℕ) :
    (candidateRowsField rank).reverse = candidateRowsEnd :: candidateRowsTallies rank := by
  simp only [candidateRowsField,List.reverse_append,List.reverse_singleton,List.reverse_replicate,List.singleton_append]

private def candidateRowsScan (rank : ℕ) (rest reverse : CandidateRowsWord) (saved : ℕ) :
    CandidateRowsRun (candidateRowsCfg (some .scan) reverse (candidateRowsField rank ++ rest) (candidateRowsTallies saved))
      (candidateRowsCfg (some .duplicate) (candidateRowsEnd :: (candidateRowsTallies rank ++ reverse)) rest
        (candidateRowsTallies (rank+saved))) (rank+1) := by
  induction rank generalizing reverse saved with
  | zero =>
    simpa only [candidateRowsField,List.replicate_zero,List.nil_append,List.singleton_append,Nat.zero_add] using
      candidateRowsOne (candidateRowsScanEnd reverse rest (candidateRowsTallies saved))
  | succ rank smaller =>
    have first := candidateRowsOne (candidateRowsScanTally reverse (candidateRowsField rank ++ rest) (candidateRowsTallies saved))
    have more := smaller (candidateRowsTally :: reverse) (saved+1)
    have word : candidateRowsField (rank+1) ++ rest = candidateRowsTally :: (candidateRowsField rank ++ rest) := by
      simp only [candidateRowsField,List.replicate_succ,List.cons_append]
    have prior : candidateRowsTallies rank ++ candidateRowsTally :: reverse = candidateRowsTallies (rank+1) ++ reverse := by
      change List.replicate rank candidateRowsTally ++ candidateRowsTally :: reverse =
        List.replicate (rank+1) candidateRowsTally ++ reverse
      rw [List.replicate_succ',List.append_assoc,List.singleton_append]
    change CandidateRowsRun _
      (candidateRowsCfg (some .scan) (candidateRowsTally :: reverse) (candidateRowsField rank ++ rest)
        (candidateRowsTallies (saved+1))) 1 at first
    rw [prior,show rank+(saved+1) = rank+1+saved by omega] at more
    simpa only [word,show 1+(rank+1) = rank+1+1 by omega] using candidateRowsThen first more

private def candidateRowsRecord (rank : ℕ) (rest reverse : CandidateRowsWord) :
    CandidateRowsRun (candidateRowsCfg (some .scan) reverse (candidateRowsField rank ++ rest) [])
      (candidateRowsCfg (some .scan) ((candidateRowsField rank ++ candidateRowsField rank).reverse ++ reverse) rest [])
      (2*(rank+1)) := by
  have first := candidateRowsScan rank rest reverse 0
  rw [Nat.add_zero] at first
  let copied := candidateRowsEnd :: (candidateRowsTallies rank ++ reverse)
  let tapes : Fin 3 → CandidateRowsWord := ![copied,rest,candidateRowsTallies rank]
  have duplicate := candidateRowsDuplicate.runAll (host := candidateRowsProgram) rfl (candidateRowsTallies rank) tapes rfl rfl
  change EvalsToInTime CandidateRowsHost.step (candidateRowsCfg (some .duplicate) copied rest (candidateRowsTallies rank))
    (some ⟨some .scan,candidateRowsInitial,Function.update
      (Function.update tapes 0 (candidateRowsEnd :: ((candidateRowsTallies rank).reverse ++ copied))) 2 []⟩)
    ((candidateRowsTallies rank).length+1) at duplicate
  simp only [tapes,candidateRowsSetFirst,candidateRowsSetThird,List.reverse_replicate,List.length_replicate] at duplicate
  change CandidateRowsRun (candidateRowsCfg (some .duplicate) copied rest (candidateRowsTallies rank))
    (candidateRowsCfg (some .scan) (candidateRowsEnd :: (candidateRowsTallies rank ++ copied)) rest []) (rank+1) at duplicate
  have output : candidateRowsEnd :: (candidateRowsTallies rank ++ copied) =
      (candidateRowsField rank ++ candidateRowsField rank).reverse ++ reverse := by
    simp only [copied,List.reverse_append,candidateRowsReverseField,List.cons_append,List.append_assoc]
  rw [output] at duplicate
  simpa only [candidateRowsTallies,List.replicate_zero,show rank+1+(rank+1) = 2*(rank+1) by omega] using
    candidateRowsThen first duplicate

private def candidateRowsCollect (ranks : List ℕ) (reverse : CandidateRowsWord) :
    CandidateRowsRun (candidateRowsCfg (some .scan) reverse (encodeSteinerUnaryVertexRanks ranks) [])
      (candidateRowsCfg (some .finish) ((steinerUnaryVertexRankCandidates ranks).reverse ++ reverse) [] [])
      (2*(encodeSteinerUnaryVertexRanks ranks).length+1) := by
  induction ranks generalizing reverse with
  | nil => exact candidateRowsOne (candidateRowsScanEmpty reverse)
  | cons rank ranks smaller =>
    let row := candidateRowsField rank ++ candidateRowsField rank
    have first := candidateRowsRecord rank (encodeSteinerUnaryVertexRanks ranks) reverse
    have more := smaller (row.reverse ++ reverse)
    have run := candidateRowsThen first more
    change CandidateRowsRun (candidateRowsCfg (some .scan) reverse (candidateRowsField rank ++ encodeSteinerUnaryVertexRanks ranks) [])
      (candidateRowsCfg (some .finish) ((row ++ steinerUnaryVertexRankCandidates ranks).reverse ++ reverse) [] [])
      (2*(candidateRowsField rank ++ encodeSteinerUnaryVertexRanks ranks).length+1)
    have clock : 2*(candidateRowsField rank ++ encodeSteinerUnaryVertexRanks ranks).length+1 =
        2*(rank+1)+(2*(encodeSteinerUnaryVertexRanks ranks).length+1) := by
      simp only [List.length_append,candidateRowsField,List.length_replicate,List.length_singleton]
      omega
    simpa only [List.reverse_append,List.append_assoc,clock] using run

theorem steinerUnaryVertexRankCandidates_length (ranks : List ℕ) :
    (steinerUnaryVertexRankCandidates ranks).length = 2*(encodeSteinerUnaryVertexRanks ranks).length := by
  induction ranks with
  | nil => rfl
  | cons rank ranks smaller =>
    change ((candidateRowsField rank ++ candidateRowsField rank) ++ steinerUnaryVertexRankCandidates ranks).length =
      2*(candidateRowsField rank ++ encodeSteinerUnaryVertexRanks ranks).length
    simp only [List.length_append,smaller]
    omega

private def candidateRowsEmit (ranks : List ℕ) :
    CandidateRowsRun (candidateRowsCfg (some .scan) [] (encodeSteinerUnaryVertexRanks ranks) [])
      (candidateRowsCfg none [] (steinerUnaryVertexRankCandidates ranks) []) (4*(encodeSteinerUnaryVertexRanks ranks).length+2) := by
  let output := steinerUnaryVertexRankCandidates ranks
  let tapes : Fin 3 → CandidateRowsWord := ![output.reverse, [], []]
  have raw := candidateRowsCollect ranks []
  simp only [List.append_nil] at raw
  have emit := candidateRowsFinish.runAll (host := candidateRowsProgram) rfl output.reverse tapes rfl rfl
  change EvalsToInTime CandidateRowsHost.step (candidateRowsCfg (some .finish) output.reverse [] [])
    (some ⟨none,candidateRowsInitial,Function.update (Function.update tapes 1 (output.reverse.reverse ++ [])) 0 []⟩)
    (output.reverse.length+1) at emit
  simp only [tapes,candidateRowsSetFirst,candidateRowsSetSecond,List.reverse_reverse,List.append_nil,List.length_reverse] at emit
  change CandidateRowsRun (candidateRowsCfg (some .finish) output.reverse [] [])
    (candidateRowsCfg none [] output []) (output.length+1) at emit
  have joined := candidateRowsThen raw emit
  have clock : 2*(encodeSteinerUnaryVertexRanks ranks).length+1+(output.length+1) =
      4*(encodeSteinerUnaryVertexRanks ranks).length+2 := by
    rw [show output.length = 2*(encodeSteinerUnaryVertexRanks ranks).length from steinerUnaryVertexRankCandidates_length ranks]
    omega
  simpa only [clock] using joined

/-- The rank stream is processed in its supplied order, including any repeated ranks. -/
def steinerUnaryVertexRankCandidatesMachine_run (ranks : List ℕ) :
    let input := encodeSteinerUnaryVertexRanks ranks
    let output := steinerUnaryVertexRankCandidates ranks
    TM2OutputsInTime steinerUnaryVertexRankCandidatesMachine input (some output) (4*input.length+2) := by
  intro input output
  let machine := steinerUnaryVertexRankCandidatesMachine
  have run := candidateRowsEmit ranks
  have start : candidateRowsCfg (some .scan) [] input [] = initList machine input := by
    apply congrArg (TM2.Cfg.mk (some CandidateRowsLabel.scan) candidateRowsInitial)
    funext port
    fin_cases port <;> rfl
  have stop : candidateRowsCfg none [] output [] = haltList machine output := by
    apply congrArg (TM2.Cfg.mk none candidateRowsInitial)
    funext port
    fin_cases port <;> rfl
  change CandidateRowsRun (candidateRowsCfg (some .scan) [] input []) (candidateRowsCfg none [] output []) _ at run
  rwa [start,stop] at run

private theorem candidateRowsOrdinalStream (ranks : List ℕ) :
    (ranks.flatMap encodeSteinerUnaryRoundingOrdinal).map steinerGraphSeedWordSymbol = encodeSteinerUnaryVertexRanks ranks := by
  induction ranks with
  | nil => rfl
  | cons rank ranks smaller =>
    simp only [List.flatMap_cons,List.map_append,smaller,encodeSteinerUnaryVertexRanks,encodeSteinerUnaryRoundingOrdinal,
      candidateRowsField,List.map_replicate,List.map_cons,List.map_nil,candidateRowsEnd]
    rfl

private noncomputable def candidateRowsEnumerate (count : ℕ) :
    CandidateRowsRun (candidateRowsCfg (some (.ordinals CandidateRowsOrdinal.main)) (candidateRowsTallies count) [] [])
      (candidateRowsCfg (some .scan) [] (encodeSteinerUnaryVertexRanks (List.range count)) []) (count^2+2*count+1) := by
  let blank : Fin 3 → CandidateRowsWord := fun _ => []
  let input := encodeSteinerUnaryRoundingOrdinalCount count
  let output := steinerUnaryRoundingOrdinals count
  have setup := StackIndexEmbedding.mountedReturn_mappedSingleton candidateRowsSlots candidateRowsTag .scan blank
    (fun _ => rfl) (initList CandidateRowsOrdinal input) CandidateRowsOrdinal.k₀ input
    (.ordinals CandidateRowsOrdinal.main) candidateRowsInitial rfl rfl (fun _ => rfl)
  have stop := StackIndexEmbedding.mountedReturn_mappedSingleton candidateRowsSlots candidateRowsTag .scan blank
    (fun _ => rfl) (haltList CandidateRowsOrdinal output) CandidateRowsOrdinal.k₁ output .scan
    candidateRowsInitial rfl rfl (fun _ => rfl)
  have run := StackIndexEmbedding.mountedReturn_run candidateRowsSlots candidateRowsTag .scan blank
    (base := CandidateRowsOrdinal.m) (host := candidateRowsProgram) (fun _ => rfl) (steinerUnaryRoundingOrdinalMachine_run count)
  rw [setup,stop] at run
  have startShape : Function.update blank 0 (input.map steinerGraphSeedWordSymbol) = ![candidateRowsTallies count,[],[]] := by
    have code : input.map steinerGraphSeedWordSymbol = candidateRowsTallies count := by
      simp only [input,encodeSteinerUnaryRoundingOrdinalCount,List.map_replicate]
      rfl
    rw [code]
    funext port
    fin_cases port <;> rfl
  have stopShape : Function.update blank 1 (output.map steinerGraphSeedWordSymbol) =
      ![[],encodeSteinerUnaryVertexRanks (List.range count),[]] := by
    have code : output.map steinerGraphSeedWordSymbol = encodeSteinerUnaryVertexRanks (List.range count) :=
      candidateRowsOrdinalStream (List.range count)
    rw [code]
    funext port
    fin_cases port <;> rfl
  change EvalsToInTime CandidateRowsHost.step
    ⟨some (.ordinals CandidateRowsOrdinal.main),candidateRowsInitial,Function.update blank 0 (input.map steinerGraphSeedWordSymbol)⟩
    (some ⟨some .scan,candidateRowsInitial,Function.update blank 1 (output.map steinerGraphSeedWordSymbol)⟩) _ at run
  simpa only [startShape,stopShape,candidateRowsCfg] using run

theorem encodeSteinerUnaryVertexRanks_range_length_le (count : ℕ) : (encodeSteinerUnaryVertexRanks (List.range count)).length ≤ count^2 := by
  induction count with
  | zero => exact Nat.zero_le _
  | succ count smaller =>
    simp only [List.range_succ,encodeSteinerUnaryVertexRanks,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,
      List.length_append,candidateRowsField,List.length_replicate,List.length_singleton]
    change ((List.range count).flatMap candidateRowsField).length ≤ count^2 at smaller
    nlinarith

/-- The original dimension in unary is the only input to the all-vertex candidate enumeration. -/
def encodeSteinerUnaryAllVertexCandidates (count : ℕ) : CandidateRowsWord := candidateRowsTallies count

/-- Return exactly the native diagonal row word of all vertices in increasing order in quadratic time. -/
noncomputable def steinerUnaryAllVertexCandidatesMachine_run (count : ℕ) :
    TM2OutputsInTime steinerUnaryAllVertexCandidatesMachine (encodeSteinerUnaryAllVertexCandidates count)
      (some (encodeSteinerUnaryIntervalVertexSummary (List.finRange count))) (5*count^2+2*count+3) := by
  let input := encodeSteinerUnaryAllVertexCandidates count
  let output := encodeSteinerUnaryIntervalVertexSummary (List.finRange count)
  have run := candidateRowsThen (candidateRowsEnumerate count) (candidateRowsEmit (List.range count))
  rw [steinerUnaryVertexRankCandidates_range] at run
  have begin : candidateRowsCfg (some (.ordinals CandidateRowsOrdinal.main)) input [] [] = initList CandidateRowsHost input := by
    apply congrArg (TM2.Cfg.mk (some (CandidateRowsLabel.ordinals CandidateRowsOrdinal.main)) candidateRowsInitial)
    funext port
    fin_cases port <;> rfl
  have finish : candidateRowsCfg none [] output [] = haltList CandidateRowsHost output := by
    apply congrArg (TM2.Cfg.mk none candidateRowsInitial)
    funext port
    fin_cases port <;> rfl
  change CandidateRowsRun (candidateRowsCfg (some (.ordinals CandidateRowsOrdinal.main)) input [] [])
    (candidateRowsCfg none [] output []) _ at run
  rw [begin,finish] at run
  have bound := encodeSteinerUnaryVertexRanks_range_length_le count
  refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
  omega

end OnlineReachabilityPreservers
