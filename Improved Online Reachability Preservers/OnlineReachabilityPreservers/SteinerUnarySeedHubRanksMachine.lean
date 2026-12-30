import OnlineReachabilityPreservers.SteinerSeedIndexValuesMachine
import OnlineReachabilityPreservers.SteinerUnaryVertexCandidateRowsMachine

/-! Keep the accepted hub ranks from the native finite-tape decoder's unary hub field. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev SeedHubRankSymbol := SteinerGraphSeedStartSymbol
private abbrev SeedHubRankWord := List SeedHubRankSymbol
private def seedHubRankTally : SeedHubRankSymbol := steinerGraphSeedWordSymbol (some true)
private def seedHubRankEnd : SeedHubRankSymbol := steinerGraphSeedWordSymbol none
private def seedHubRankRowEnd : SeedHubRankSymbol := .inr (.inr (.inl false))
private def seedHubRankFieldEnd : SeedHubRankSymbol := steinerSeedIndexFieldEnd false
private abbrev seedHubRankTallies (value : ℕ) : SeedHubRankWord := List.replicate value seedHubRankTally
private abbrev seedHubRejectionMarks (count : ℕ) : SeedHubRankWord := List.replicate count seedHubRankEnd

/-- Read the actual unary hub field, with the decoder's remaining fields behind its delimiter. -/
def encodeSteinerUnarySeedHubRanks {n : ℕ} (draws : List (Fin n × ℕ)) (suffix : SeedHubRankWord) : SeedHubRankWord :=
  encodeSteinerSeedIndexUnaryField draws ++ seedHubRankFieldEnd :: suffix

/-- Retain the accepted rank of each draw in its original order. -/
def steinerUnarySeedHubRankAnswer {n : ℕ} (draws : List (Fin n × ℕ)) : SeedHubRankWord :=
  encodeSteinerUnaryVertexRanks (draws.map fun draw => draw.1.val)

private theorem seedHubRankInput_cons {n : ℕ} (head : Fin n × ℕ) (rest : List (Fin n × ℕ)) (suffix : SeedHubRankWord) :
    encodeSteinerUnarySeedHubRanks (head :: rest) suffix = seedHubRankTallies head.1.val ++ seedHubRankEnd ::
      (seedHubRejectionMarks head.2 ++ seedHubRankRowEnd :: encodeSteinerUnarySeedHubRanks rest suffix) := by
  simp only [encodeSteinerUnarySeedHubRanks,encodeSteinerSeedIndexUnaryField,List.flatMap_cons,List.append_assoc,List.cons_append]
  rfl

private theorem seedHubRankAnswer_cons {n : ℕ} (head : Fin n × ℕ) (rest : List (Fin n × ℕ)) :
    steinerUnarySeedHubRankAnswer (head :: rest) = (seedHubRankTallies head.1.val ++ [seedHubRankEnd]) ++
      steinerUnarySeedHubRankAnswer rest := rfl

private instance : DecidableEq SeedHubRankSymbol :=
  inferInstanceAs (DecidableEq (Unit ⊕ (Bool ⊕ (Bool ⊕ Option Bool))))
private instance : Fintype SeedHubRankSymbol := steinerUnaryVertexRankCandidatesMachine.Γk₀Fin

private inductive SeedHubRankLabel where
  | rank
  | rejectionCount
  | restore
  deriving DecidableEq

private instance : Fintype SeedHubRankLabel where
  elems := {.rank,.rejectionCount,.restore}
  complete label := by cases label <;> decide

private abbrev SeedHubRankRegister := Option SeedHubRankSymbol
private abbrev SeedHubRankCode := StackMachineTag.Program (Fin 3) SeedHubRankSymbol SeedHubRankLabel SeedHubRankRegister

private def seedHubRankRestore : StackPrefixMove (Fin 3) SeedHubRankSymbol SeedHubRankLabel SeedHubRankRegister where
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

private def seedHubRankNext (label : SeedHubRankLabel) : SeedHubRankCode := load (fun _ => none) (goto fun _ => label)

private def seedHubRankProgram : SeedHubRankLabel → SeedHubRankCode
  | .rank => pop 0 (fun _ => id) <|
      branch (fun seen => decide (seen = some seedHubRankTally))
        (push 1 (fun _ => seedHubRankTally) (seedHubRankNext .rank))
        (branch (fun seen => decide (seen = some seedHubRankEnd))
          (push 1 (fun _ => seedHubRankEnd) (seedHubRankNext .rejectionCount)) (seedHubRankNext .restore))
  | .rejectionCount => pop 0 (fun _ => id) <|
      branch (fun seen => decide (seen = some seedHubRankEnd)) (seedHubRankNext .rejectionCount) (seedHubRankNext .rank)
  | .restore => seedHubRankRestore.code

/-- Extract the native accepted hub ranks while leaving every following symbol on the input tape. -/
abbrev steinerUnarySeedHubRanksMachine : FinTM2 where
  K := Fin 3
  k₀ := 0
  k₁ := 2
  Γ _ := SeedHubRankSymbol
  Λ := SeedHubRankLabel
  main := .rank
  σ := SeedHubRankRegister
  initialState := none
  m := seedHubRankProgram

private abbrev SeedHubRankHost := steinerUnarySeedHubRanksMachine
private def seedHubRankCfg (label : Option SeedHubRankLabel) (source saved output : SeedHubRankWord) : SeedHubRankHost.Cfg :=
  ⟨label,none,![source,saved,output]⟩
private abbrev SeedHubRankRun (first last : SeedHubRankHost.Cfg) (ticks : ℕ) :=
  EvalsToInTime SeedHubRankHost.step first (some last) ticks

private def seedHubRankOne {first last : SeedHubRankHost.Cfg} (step : SeedHubRankHost.step first = some last) :
    SeedHubRankRun first last 1 := ⟨⟨1,step⟩,le_rfl⟩

private def seedHubRankThen {first middle last : SeedHubRankHost.Cfg} {x y : ℕ}
    (before : SeedHubRankRun first middle x) (after : SeedHubRankRun middle last y) : SeedHubRankRun first last (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ before after

private theorem seedHubRankSetSource (source saved output word : SeedHubRankWord) :
    Function.update (![source,saved,output] : Fin 3 → SeedHubRankWord) 0 word = ![word,saved,output] := by
  funext port
  fin_cases port <;> rfl
private theorem seedHubRankSetSaved (source saved output word : SeedHubRankWord) :
    Function.update (![source,saved,output] : Fin 3 → SeedHubRankWord) 1 word = ![source,word,output] := by
  funext port
  fin_cases port <;> rfl
private theorem seedHubRankSetOutput (source saved output word : SeedHubRankWord) :
    Function.update (![source,saved,output] : Fin 3 → SeedHubRankWord) 2 word = ![source,saved,word] := by
  funext port
  fin_cases port <;> rfl

private theorem seedHubRankReadTally (source saved : SeedHubRankWord) :
    SeedHubRankHost.step (seedHubRankCfg (some .rank) (seedHubRankTally :: source) saved []) =
      some (seedHubRankCfg (some .rank) source (seedHubRankTally :: saved) []) := by
  change some (⟨some .rank,none,Function.update (Function.update
    ![seedHubRankTally :: source,saved,[]] 0 source) 1 (seedHubRankTally :: saved)⟩ : SeedHubRankHost.Cfg) = _
  simp only [seedHubRankSetSource,seedHubRankSetSaved,seedHubRankCfg]
  rfl

private theorem seedHubRankReadEnd (source saved : SeedHubRankWord) :
    SeedHubRankHost.step (seedHubRankCfg (some .rank) (seedHubRankEnd :: source) saved []) =
      some (seedHubRankCfg (some .rejectionCount) source (seedHubRankEnd :: saved) []) := by
  change some (⟨some .rejectionCount,none,Function.update (Function.update
    ![seedHubRankEnd :: source,saved,[]] 0 source) 1 (seedHubRankEnd :: saved)⟩ : SeedHubRankHost.Cfg) = _
  simp only [seedHubRankSetSource,seedHubRankSetSaved,seedHubRankCfg]
  rfl

private theorem seedHubRankReadRejection (source saved : SeedHubRankWord) :
    SeedHubRankHost.step (seedHubRankCfg (some .rejectionCount) (seedHubRankEnd :: source) saved []) =
      some (seedHubRankCfg (some .rejectionCount) source saved []) := by
  change some (⟨some .rejectionCount,none,Function.update
    ![seedHubRankEnd :: source,saved,[]] 0 source⟩ : SeedHubRankHost.Cfg) = _
  simp only [seedHubRankSetSource,seedHubRankCfg]
  rfl

private theorem seedHubRankReadRowEnd (source saved : SeedHubRankWord) :
    SeedHubRankHost.step (seedHubRankCfg (some .rejectionCount) (seedHubRankRowEnd :: source) saved []) =
      some (seedHubRankCfg (some .rank) source saved []) := by
  change some (⟨some .rank,none,Function.update
    ![seedHubRankRowEnd :: source,saved,[]] 0 source⟩ : SeedHubRankHost.Cfg) = _
  simp only [seedHubRankSetSource,seedHubRankCfg]
  rfl

private theorem seedHubRankReadFieldEnd (source saved : SeedHubRankWord) :
    SeedHubRankHost.step (seedHubRankCfg (some .rank) (seedHubRankFieldEnd :: source) saved []) =
      some (seedHubRankCfg (some .restore) source saved []) := by
  change some (⟨some .restore,none,Function.update
    ![seedHubRankFieldEnd :: source,saved,[]] 0 source⟩ : SeedHubRankHost.Cfg) = _
  simp only [seedHubRankSetSource,seedHubRankCfg]
  rfl

private def seedHubRankReadValue (rank : ℕ) (source saved : SeedHubRankWord) :
    SeedHubRankRun (seedHubRankCfg (some .rank) (seedHubRankTallies rank ++ seedHubRankEnd :: source) saved [])
      (seedHubRankCfg (some .rejectionCount) source (seedHubRankEnd :: (seedHubRankTallies rank ++ saved)) []) (rank+1) := by
  induction rank generalizing saved with
  | zero => exact seedHubRankOne (seedHubRankReadEnd source saved)
  | succ rank smaller =>
    have first := seedHubRankOne (seedHubRankReadTally (seedHubRankTallies rank ++ seedHubRankEnd :: source) saved)
    have rest := smaller (seedHubRankTally :: saved)
    have collected : seedHubRankTallies rank ++ seedHubRankTally :: saved = seedHubRankTallies (rank+1) ++ saved := by
      change List.replicate rank seedHubRankTally ++ seedHubRankTally :: saved =
        List.replicate (rank+1) seedHubRankTally ++ saved
      rw [List.replicate_succ',List.append_assoc,List.singleton_append]
    rw [collected] at rest
    change SeedHubRankRun (seedHubRankCfg (some .rank)
      (seedHubRankTally :: (seedHubRankTallies rank ++ seedHubRankEnd :: source)) saved []) _ _
    simpa only [show 1+(rank+1) = rank+1+1 by omega] using seedHubRankThen first rest

private def seedHubRankReadCounts (count : ℕ) (source saved : SeedHubRankWord) :
    SeedHubRankRun (seedHubRankCfg (some .rejectionCount) (seedHubRejectionMarks count ++ seedHubRankRowEnd :: source) saved [])
      (seedHubRankCfg (some .rank) source saved []) (count+1) := by
  induction count with
  | zero => exact seedHubRankOne (seedHubRankReadRowEnd source saved)
  | succ count smaller =>
    have first := seedHubRankOne (seedHubRankReadRejection (seedHubRejectionMarks count ++ seedHubRankRowEnd :: source) saved)
    change SeedHubRankRun (seedHubRankCfg (some .rejectionCount)
      (seedHubRankEnd :: (seedHubRejectionMarks count ++ seedHubRankRowEnd :: source)) saved []) _ _
    simpa only [show 1+(count+1) = count+1+1 by omega] using seedHubRankThen first smaller

private theorem seedHubRankInputLength {n : ℕ} (head : Fin n × ℕ) (rest : List (Fin n × ℕ)) :
    (encodeSteinerSeedIndexUnaryField (head :: rest)).length =
      head.1.val+1+(head.2+1)+(encodeSteinerSeedIndexUnaryField rest).length := by
  simp only [encodeSteinerSeedIndexUnaryField,List.flatMap_cons,List.length_append,List.length_replicate,List.length_cons,List.length_nil]
  omega

private def seedHubRankCollect {n : ℕ} (draws : List (Fin n × ℕ)) (suffix saved : SeedHubRankWord) :
    SeedHubRankRun (seedHubRankCfg (some .rank) (encodeSteinerUnarySeedHubRanks draws suffix) saved [])
      (seedHubRankCfg (some .restore) suffix ((steinerUnarySeedHubRankAnswer draws).reverse ++ saved) [])
      ((encodeSteinerSeedIndexUnaryField draws).length+1) := by
  induction draws generalizing saved with
  | nil => exact seedHubRankOne (seedHubRankReadFieldEnd suffix saved)
  | cons head draws smaller =>
    let unread := encodeSteinerUnarySeedHubRanks draws suffix
    let collected := seedHubRankEnd :: (seedHubRankTallies head.1.val ++ saved)
    have value := seedHubRankReadValue head.1.val (seedHubRejectionMarks head.2 ++ seedHubRankRowEnd :: unread) saved
    have skipped := seedHubRankReadCounts head.2 unread collected
    have returned := seedHubRankThen (seedHubRankThen value skipped) (smaller collected)
    have output : (steinerUnarySeedHubRankAnswer (head::draws)).reverse ++ saved =
        (steinerUnarySeedHubRankAnswer draws).reverse ++ collected := by
      simp only [seedHubRankAnswer_cons,List.reverse_append,List.reverse_cons,List.reverse_replicate,
        List.append_assoc,List.singleton_append,collected]
      rfl
    rw [seedHubRankInput_cons,output,seedHubRankInputLength]
    simpa only [Nat.add_assoc] using returned

/-- Removing the rejection digits and row ends does not increase the word length. -/
theorem steinerUnarySeedHubRankAnswer_length_le {n : ℕ} (draws : List (Fin n × ℕ)) :
    (steinerUnarySeedHubRankAnswer draws).length ≤ (encodeSteinerSeedIndexUnaryField draws).length := by
  induction draws with
  | nil => exact Nat.zero_le _
  | cons head draws smaller =>
    rw [seedHubRankAnswer_cons,seedHubRankInputLength]
    simp only [List.length_append,List.length_replicate,List.length_singleton]
    omega

/-- Read the unary hub field exactly and never traverse the decoder's following fields. -/
def steinerUnarySeedHubRanksMachine_run {n : ℕ} (draws : List (Fin n × ℕ)) (suffix : SeedHubRankWord) :
    let input := encodeSteinerUnarySeedHubRanks draws suffix
    let output := steinerUnarySeedHubRankAnswer draws
    EvalsToInTime steinerUnarySeedHubRanksMachine.step (initList steinerUnarySeedHubRanksMachine input)
      (some ⟨none,none,![suffix,[],output]⟩) (2*(encodeSteinerSeedIndexUnaryField draws).length+2) := by
  intro input output
  let tapes : Fin 3 → SeedHubRankWord := ![suffix,output.reverse,[]]
  have collected := seedHubRankCollect draws suffix []
  simp only [List.append_nil] at collected
  have restore := seedHubRankRestore.runAll (host := seedHubRankProgram) rfl output.reverse tapes rfl rfl
  change EvalsToInTime SeedHubRankHost.step (seedHubRankCfg (some .restore) suffix output.reverse [])
    (some ⟨none,none,Function.update (Function.update tapes 2 (output.reverse.reverse ++ [])) 1 []⟩)
    (output.reverse.length+1) at restore
  simp only [tapes,seedHubRankSetOutput,seedHubRankSetSaved,List.reverse_reverse,List.append_nil,List.length_reverse] at restore
  change SeedHubRankRun (seedHubRankCfg (some .restore) suffix output.reverse [])
    (seedHubRankCfg none suffix [] output) (output.length+1) at restore
  have joined := seedHubRankThen collected restore
  change SeedHubRankRun (seedHubRankCfg (some .rank) input [] []) (seedHubRankCfg none suffix [] output) _ at joined
  have entry : seedHubRankCfg (some .rank) input [] [] = initList SeedHubRankHost input := by
    apply congrArg (TM2.Cfg.mk (some SeedHubRankLabel.rank) none)
    funext port
    fin_cases port <;> rfl
  rw [entry] at joined
  have fits : output.length ≤ (encodeSteinerSeedIndexUnaryField draws).length := steinerUnarySeedHubRankAnswer_length_le draws
  exact ⟨joined.toEvalsTo,joined.steps_le_m.trans (by omega)⟩

private abbrev SeedHubCandidateRows := steinerUnaryVertexRankCandidatesMachine
private instance : Fintype SeedHubCandidateRows.Λ := SeedHubCandidateRows.ΛFin
private instance : Fintype SeedHubCandidateRows.σ := SeedHubCandidateRows.σFin

private inductive SeedHubCandidateLabel where
  | extract (state : SeedHubRankHost.Λ)
  | form (state : SeedHubCandidateRows.Λ)
  | finish
  deriving Fintype

private abbrev SeedHubCandidateRegister := SeedHubRankHost.σ × SeedHubCandidateRows.σ
private abbrev SeedHubCandidateCode := StackMachineTag.Program (Fin 4) SeedHubRankSymbol SeedHubCandidateLabel SeedHubCandidateRegister
private def seedHubCandidateInitial : SeedHubCandidateRegister := (SeedHubRankHost.initialState, SeedHubCandidateRows.initialState)
private def seedHubCandidateExtractSlots : Fin 3 ↪ Fin 4 := Fin.castLEEmb (by decide)
private def seedHubCandidateRowSlots : Fin 3 ↪ Fin 4 where
  toFun port := ⟨port.val+1,by have below := port.isLt; omega⟩
  inj' := by
    intro first second equal
    have values := congrArg Fin.val equal
    apply Fin.ext
    change first.val+1 = second.val+1 at values
    omega

private def seedHubCandidateExtractTag : StackMachineTag SeedHubRankSymbol SeedHubRankSymbol
    SeedHubRankHost.Λ SeedHubCandidateLabel SeedHubRankHost.σ SeedHubCandidateRegister where
  writeSymbol := id
  readSymbol := some
  writeLabel := .extract
  writeRegister state := (state,SeedHubCandidateRows.initialState)
  readRegister := Prod.fst
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def seedHubCandidateRowTag : StackMachineTag SeedHubRankSymbol SeedHubRankSymbol
    SeedHubCandidateRows.Λ SeedHubCandidateLabel SeedHubCandidateRows.σ SeedHubCandidateRegister where
  writeSymbol := id
  readSymbol := some
  writeLabel := .form
  writeRegister state := (SeedHubRankHost.initialState,state)
  readRegister := Prod.snd
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def seedHubCandidateProgram : SeedHubCandidateLabel → SeedHubCandidateCode
  | .extract state => StackIndexEmbedding.statement seedHubCandidateExtractSlots
      (seedHubCandidateExtractTag.returningStatement (.form SeedHubCandidateRows.main) (SeedHubRankHost.m state))
  | .form state => StackIndexEmbedding.statement seedHubCandidateRowSlots
      (seedHubCandidateRowTag.returningStatement .finish (SeedHubCandidateRows.m state))
  | .finish => halt

/-- Form the exact diagonal row word from the hub draws in the native unary decoder packet. -/
abbrev steinerUnarySeedHubCandidatesMachine : FinTM2 where
  K := Fin 4
  k₀ := 0
  k₁ := 2
  Γ _ := SeedHubRankSymbol
  Λ := SeedHubCandidateLabel
  main := .extract SeedHubRankHost.main
  σ := SeedHubCandidateRegister
  initialState := seedHubCandidateInitial
  m := seedHubCandidateProgram

private abbrev SeedHubCandidateHost := steinerUnarySeedHubCandidatesMachine
private def seedHubCandidateTapes (trailer rows : SeedHubRankWord) : Fin 4 → SeedHubRankWord := ![trailer,[],rows,[]]
private def seedHubCandidateCfg (label : Option SeedHubCandidateLabel) (trailer rows : SeedHubRankWord) : SeedHubCandidateHost.Cfg :=
  ⟨label,seedHubCandidateInitial,seedHubCandidateTapes trailer rows⟩
private abbrev SeedHubCandidateRun (first last : SeedHubCandidateHost.Cfg) (ticks : ℕ) :=
  EvalsToInTime SeedHubCandidateHost.step first (some last) ticks

private def seedHubCandidateThen {first middle last : SeedHubCandidateHost.Cfg} {x y : ℕ}
    (before : SeedHubCandidateRun first middle x) (after : SeedHubCandidateRun middle last y) : SeedHubCandidateRun first last (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ before after

private theorem seedHubCandidateExtractTapes (suffix ranks : SeedHubRankWord) :
    StackIndexEmbedding.tapesAt seedHubCandidateExtractSlots
      (fun k => ((![suffix,[],ranks] : Fin 3 → SeedHubRankWord) k).map id) (fun _ => []) = seedHubCandidateTapes suffix ranks := by
  funext port
  by_cases embedded : ∃ k, seedHubCandidateExtractSlots k = port
  · obtain ⟨k,rfl⟩ := embedded
    rw [StackIndexEmbedding.tapesAt_image,List.map_id]
    fin_cases k <;> rfl
  · rw [StackIndexEmbedding.tapesAt_extra _ _ _ (fun k equal => embedded ⟨k,equal⟩)]
    fin_cases port
    · exact False.elim (embedded ⟨0,rfl⟩)
    · exact False.elim (embedded ⟨1,rfl⟩)
    · exact False.elim (embedded ⟨2,rfl⟩)
    · rfl

private noncomputable def seedHubCandidateExtract {n : ℕ} (draws : List (Fin n × ℕ)) (suffix : SeedHubRankWord) :
    let input := encodeSteinerUnarySeedHubRanks draws suffix
    let output := steinerUnarySeedHubRankAnswer draws
    SeedHubCandidateRun (initList SeedHubCandidateHost input)
      (seedHubCandidateCfg (some (.form SeedHubCandidateRows.main)) suffix output)
      (2*(encodeSteinerSeedIndexUnaryField draws).length+2) := by
  intro input output
  let next : SeedHubCandidateLabel := .form SeedHubCandidateRows.main
  let empty : Fin 4 → SeedHubRankWord := fun _ => []
  have first := StackIndexEmbedding.mountedReturn_singleton seedHubCandidateExtractSlots seedHubCandidateExtractTag next
    empty (fun _ => rfl) rfl (initList SeedHubRankHost input) SeedHubRankHost.k₀ input (.extract SeedHubRankHost.main)
    seedHubCandidateInitial rfl rfl (fun _ => rfl)
  have run := StackIndexEmbedding.mountedReturn_run seedHubCandidateExtractSlots seedHubCandidateExtractTag next
    empty (base := SeedHubRankHost.m) (host := seedHubCandidateProgram) (fun _ => rfl) (steinerUnarySeedHubRanksMachine_run draws suffix)
  rw [first] at run
  have inputShape : (⟨some (.extract SeedHubRankHost.main),seedHubCandidateInitial,Function.update empty 0 input⟩ : SeedHubCandidateHost.Cfg) =
      initList SeedHubCandidateHost input := by
    apply congrArg (TM2.Cfg.mk (some (SeedHubCandidateLabel.extract SeedHubRankHost.main)) seedHubCandidateInitial)
    funext port
    exact Function.update_apply empty 0 input port
  have outputShape : StackIndexEmbedding.mountedReturn seedHubCandidateExtractSlots seedHubCandidateExtractTag next empty
      (⟨none,none,![suffix,[],output]⟩ : SeedHubRankHost.Cfg) = seedHubCandidateCfg (some next) suffix output := by
    exact congrArg (TM2.Cfg.mk (some next) seedHubCandidateInitial) (seedHubCandidateExtractTapes suffix output)
  change EvalsToInTime SeedHubCandidateHost.step
    ⟨some (.extract SeedHubRankHost.main),seedHubCandidateInitial,Function.update empty 0 input⟩
    (some (StackIndexEmbedding.mountedReturn seedHubCandidateExtractSlots seedHubCandidateExtractTag next empty
      (⟨none,none,![suffix,[],output]⟩ : SeedHubRankHost.Cfg))) _ at run
  rwa [inputShape,outputShape] at run

private noncomputable def seedHubCandidateForm (ranks : List ℕ) (suffix : SeedHubRankWord) :
    let input := encodeSteinerUnaryVertexRanks ranks
    let output := steinerUnaryVertexRankCandidates ranks
    SeedHubCandidateRun (seedHubCandidateCfg (some (.form SeedHubCandidateRows.main)) suffix input)
      (seedHubCandidateCfg (some .finish) suffix output) (4*input.length+2) := by
  intro input output
  let extra := seedHubCandidateTapes suffix []
  have unused (port : Fin 3) : extra (seedHubCandidateRowSlots port) = [] := by
    fin_cases port <;> rfl
  have first := StackIndexEmbedding.mountedReturn_singleton seedHubCandidateRowSlots seedHubCandidateRowTag .finish
    extra unused rfl (initList SeedHubCandidateRows input) SeedHubCandidateRows.k₀ input (.form SeedHubCandidateRows.main)
    seedHubCandidateInitial rfl rfl (fun _ => rfl)
  have last := StackIndexEmbedding.mountedReturn_singleton seedHubCandidateRowSlots seedHubCandidateRowTag .finish
    extra unused rfl (haltList SeedHubCandidateRows output) SeedHubCandidateRows.k₁ output .finish
    seedHubCandidateInitial rfl rfl (fun _ => rfl)
  have run := StackIndexEmbedding.mountedReturn_run seedHubCandidateRowSlots seedHubCandidateRowTag .finish
    extra (base := SeedHubCandidateRows.m) (host := seedHubCandidateProgram) (fun _ => rfl)
    (steinerUnaryVertexRankCandidatesMachine_run ranks)
  rw [first,last] at run
  have tapes (word : SeedHubRankWord) : Function.update extra 2 word = seedHubCandidateTapes suffix word := by
    funext port
    fin_cases port <;> rfl
  change EvalsToInTime SeedHubCandidateHost.step ⟨some (.form SeedHubCandidateRows.main),seedHubCandidateInitial,Function.update extra 2 input⟩
    (some ⟨some .finish,seedHubCandidateInitial,Function.update extra 2 output⟩) _ at run
  simpa only [tapes,seedHubCandidateCfg] using run

/-- The exact accepted vertices become diagonal candidates, in draw order, at linear cost in the hub field. -/
noncomputable def steinerUnarySeedHubCandidatesMachine_run {n : ℕ} (draws : List (Fin n × ℕ)) (suffix : SeedHubRankWord) :
    let input := encodeSteinerUnarySeedHubRanks draws suffix
    let output := encodeSteinerUnaryIntervalVertexSummary (draws.map Prod.fst)
    EvalsToInTime steinerUnarySeedHubCandidatesMachine.step (initList steinerUnarySeedHubCandidatesMachine input)
      (some ⟨none,seedHubCandidateInitial,![suffix,[],output,[]]⟩) (6*(encodeSteinerSeedIndexUnaryField draws).length+5) := by
  intro input output
  let ranks := (draws.map Prod.fst).map Fin.val
  have extracted := seedHubCandidateExtract draws suffix
  have formed := seedHubCandidateForm ranks suffix
  have ranksShape : steinerUnarySeedHubRankAnswer draws = encodeSteinerUnaryVertexRanks ranks := by
    simp only [ranks,List.map_map,Function.comp_def,steinerUnarySeedHubRankAnswer]
  rw [ranksShape] at extracted
  rw [show steinerUnaryVertexRankCandidates ranks = output from
    steinerUnaryVertexRankCandidates_vertices (draws.map Prod.fst)] at formed
  have halted : SeedHubCandidateRun (seedHubCandidateCfg (some .finish) suffix output)
      (seedHubCandidateCfg none suffix output) 1 := ⟨⟨1,rfl⟩,le_rfl⟩
  have joined := seedHubCandidateThen (seedHubCandidateThen extracted formed) halted
  have fits : (encodeSteinerUnaryVertexRanks ranks).length ≤ (encodeSteinerSeedIndexUnaryField draws).length := by
    simpa only [ranks,List.map_map,Function.comp_def,steinerUnarySeedHubRankAnswer] using steinerUnarySeedHubRankAnswer_length_le draws
  refine ⟨joined.toEvalsTo,joined.steps_le_m.trans ?_⟩
  change 2*(encodeSteinerSeedIndexUnaryField draws).length+2+ (4*(encodeSteinerUnaryVertexRanks ranks).length+2)+1 ≤ _
  omega

end OnlineReachabilityPreservers
