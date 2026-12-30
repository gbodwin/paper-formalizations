import OnlineReachabilityPreservers.SteinerUnaryForestWeightedFinalTableMachine

/-! Compute the signed capacity table from a shared context and compact weighted rows. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev StoredCapacitiesSymbol := SteinerWeightedCapacityTableSymbol
private def storedCapacitiesMark : StoredCapacitiesSymbol := Sum.inl ()
/-- A signed table begins with the vertex count in the capacity alphabet. -/
def encodeSteinerUnaryWeightedCapacityVertexHeader (n : ℕ) : List StoredCapacitiesSymbol :=
  (encodeSteinerUnaryResidualGraph (n := n) []).map Sum.inr

/-- Give the vertex count, one capacity context and the current compact weighted rows. -/
def encodeSteinerUnaryWeightedStoredCapacities {n : ℕ} (free : List (Fin n × Fin n)) (ceiling : List Bool)
    (supply : ℕ) (rows : List (BinaryWeightedPairRow (Fin n))) : List StoredCapacitiesSymbol :=
  encodeSteinerUnaryWeightedCapacityVertexHeader n ++ storedCapacitiesMark :: encodeSteinerUnaryWeightedCapacityPackets free ceiling supply rows

/-- The compact input uses the table extracted from the weighted trace with one shared context. -/
theorem encodeSteinerUnaryWeightedStoredCapacities_finalTable {n : ℕ} (free : List (Fin n × Fin n)) (ceiling : List Bool)
    (supply : ℕ) (rows : List (BinaryWeightedPairRow (Fin n))) :
    encodeSteinerUnaryWeightedStoredCapacities free ceiling supply rows =
      encodeSteinerUnaryWeightedCapacityVertexHeader n ++ storedCapacitiesMark ::
        ((encodeSteinerUnaryWeightedCapacityContext free ceiling supply).map Sum.inr ++
          storedCapacitiesMark :: steinerUnaryForestWeightedFinalTableAnswer rows) := rfl

private theorem storedCapacitiesExpanded {n : ℕ} (free : List (Fin n × Fin n)) (ceiling : List Bool) (supply : ℕ)
    (rows : List (BinaryWeightedPairRow (Fin n))) :
    encodeSteinerUnaryWeightedCapacityTable free ceiling supply rows =
      encodeSteinerUnaryWeightedCapacityVertexHeader n ++ storedCapacitiesMark :: steinerUnaryWeightedCapacityPacketsAnswer free ceiling supply rows := rfl

private abbrev StoredCapacitiesPackets := steinerUnaryWeightedCapacityPacketsMachine
private abbrev StoredCapacitiesTable := steinerUnaryWeightedCapacityTableMachine
private instance : Fintype StoredCapacitiesPackets.Λ := StoredCapacitiesPackets.ΛFin
private instance : Fintype StoredCapacitiesPackets.σ := StoredCapacitiesPackets.σFin
private instance : Fintype StoredCapacitiesTable.Λ := StoredCapacitiesTable.ΛFin
private instance : Fintype StoredCapacitiesTable.σ := StoredCapacitiesTable.σFin
private instance : DecidableEq StoredCapacitiesSymbol :=
  inferInstanceAs (DecidableEq (Unit ⊕ (Unit ⊕ (Bool ⊕ (Bool ⊕ Option Bool)))))

private inductive StoredCapacitiesLabel where
  | saveHeader | packets (state : StoredCapacitiesPackets.Λ) | writeBoundary | restoreHeader
  | table (state : StoredCapacitiesTable.Λ) | finish
  deriving Fintype

private abbrev StoredCapacitiesRegister := Option StoredCapacitiesSymbol × StoredCapacitiesPackets.σ × StoredCapacitiesTable.σ
private abbrev StoredCapacitiesCode := StackMachineTag.Program (Fin 24) StoredCapacitiesSymbol StoredCapacitiesLabel StoredCapacitiesRegister
private abbrev StoredCapacitiesTapes := Fin 24 → List StoredCapacitiesSymbol

private def storedCapacitiesRegister (seen : Option StoredCapacitiesSymbol) : StoredCapacitiesRegister :=
  (seen,StoredCapacitiesPackets.initialState,StoredCapacitiesTable.initialState)
private def storedCapacitiesInitial := storedCapacitiesRegister none
private def storedCapacitiesPacketsSlots : Fin 17 ↪ Fin 24 :=
  (Fin.castLEEmb (by decide)).trans (Equiv.swap (12 : Fin 24) 19).toEmbedding
private def storedCapacitiesTableSlots : Fin 23 ↪ Fin 24 := Fin.castLEEmb (by decide)

private def storedCapacitiesPacketsTag : StackMachineTag StoredCapacitiesSymbol StoredCapacitiesSymbol
    StoredCapacitiesPackets.Λ StoredCapacitiesLabel StoredCapacitiesPackets.σ StoredCapacitiesRegister where
  writeSymbol := id
  readSymbol := some
  writeLabel := .packets
  writeRegister state := (none,state,StoredCapacitiesTable.initialState)
  readRegister state := state.2.1
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def storedCapacitiesTableTag : StackMachineTag StoredCapacitiesSymbol StoredCapacitiesSymbol
    StoredCapacitiesTable.Λ StoredCapacitiesLabel StoredCapacitiesTable.σ StoredCapacitiesRegister where
  writeSymbol := id
  readSymbol := some
  writeLabel := .table
  writeRegister state := (none,StoredCapacitiesPackets.initialState,state)
  readRegister state := state.2.2
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def storedCapacitiesMove (source destination : Fin 24) (apart : source ≠ destination)
    (boundary : Option StoredCapacitiesSymbol) (again after : StoredCapacitiesLabel) :
    StackPrefixMove (Fin 24) StoredCapacitiesSymbol StoredCapacitiesLabel StoredCapacitiesRegister where
  source := source
  destination := destination
  apart := apart
  delimiter := boundary
  insert := []
  again := again
  after := some after
  initial := storedCapacitiesInitial
  record := storedCapacitiesRegister
  read := Prod.fst
  read_record _ := rfl

private def storedCapacitiesSave := storedCapacitiesMove 11 23 (by decide) (some storedCapacitiesMark)
  .saveHeader (.packets StoredCapacitiesPackets.main)
private def storedCapacitiesRestore := storedCapacitiesMove 23 19 (by decide) none
  .restoreHeader (.table StoredCapacitiesTable.main)

private def storedCapacitiesProgram : StoredCapacitiesLabel → StoredCapacitiesCode
  | .saveHeader => storedCapacitiesSave.code
  | .packets state => StackIndexEmbedding.statement storedCapacitiesPacketsSlots
    (storedCapacitiesPacketsTag.returningStatement .writeBoundary (StoredCapacitiesPackets.m state))
  | .writeBoundary => push 19 (fun _ => storedCapacitiesMark)
    (load (fun _ => storedCapacitiesInitial) (goto fun _ => .restoreHeader))
  | .restoreHeader => storedCapacitiesRestore.code
  | .table state => StackIndexEmbedding.statement storedCapacitiesTableSlots
    (storedCapacitiesTableTag.returningStatement .finish (StoredCapacitiesTable.m state))
  | .finish => load (fun _ => storedCapacitiesInitial) halt

/-- Build the exact signed capacities without materializing capacity requests at the entry point. -/
abbrev steinerUnaryWeightedStoredCapacitiesMachine : FinTM2 where
  K := Fin 24
  k₀ := 11
  k₁ := 22
  Γ _ := StoredCapacitiesSymbol
  Λ := StoredCapacitiesLabel
  σ := StoredCapacitiesRegister
  m := storedCapacitiesProgram
  main := .saveHeader
  initialState := storedCapacitiesInitial

private def storedCapacitiesPassive (header : List StoredCapacitiesSymbol) : StoredCapacitiesTapes :=
  Function.update (fun _ => []) 23 header
private def storedCapacitiesTapes (port : Fin 24) (word header : List StoredCapacitiesSymbol) : StoredCapacitiesTapes :=
  Function.update (storedCapacitiesPassive header) port word
private def storedCapacitiesCfg (label : Option StoredCapacitiesLabel) (port : Fin 24)
    (word header : List StoredCapacitiesSymbol) : steinerUnaryWeightedStoredCapacitiesMachine.Cfg :=
  ⟨label,storedCapacitiesInitial,storedCapacitiesTapes port word header⟩
private abbrev StoredCapacitiesRun (a b : steinerUnaryWeightedStoredCapacitiesMachine.Cfg) (clock : ℕ) :=
  EvalsToInTime steinerUnaryWeightedStoredCapacitiesMachine.step a (some b) clock

private theorem storedCapacitiesPlain (port : Fin 24) (word : List StoredCapacitiesSymbol) :
    storedCapacitiesTapes port word [] = fun slot => if slot = port then word else [] := by
  funext slot
  by_cases here : slot = port
  · subst slot; simp [storedCapacitiesTapes]
  · simp [storedCapacitiesTapes,storedCapacitiesPassive,Function.update_of_ne,here]

private def storedCapacitiesOne {a b : steinerUnaryWeightedStoredCapacitiesMachine.Cfg}
    (transition : steinerUnaryWeightedStoredCapacitiesMachine.step a = some b) : StoredCapacitiesRun a b 1 :=
  ⟨⟨1,transition⟩,le_rfl⟩
private def storedCapacitiesThen {a b c : steinerUnaryWeightedStoredCapacitiesMachine.Cfg} {x y : ℕ}
    (first : StoredCapacitiesRun a b x) (second : StoredCapacitiesRun b c y) : StoredCapacitiesRun a c (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ first second

private def storedCapacitiesSaveRun (n : ℕ) (compact : List StoredCapacitiesSymbol) :
    let H := encodeSteinerUnaryWeightedCapacityVertexHeader n
    StoredCapacitiesRun (storedCapacitiesCfg (some .saveHeader) 11 (H++storedCapacitiesMark::compact) [])
      (storedCapacitiesCfg (some (.packets StoredCapacitiesPackets.main)) 11 compact H.reverse) (H.length+1) := by
  let H := encodeSteinerUnaryWeightedCapacityVertexHeader n
  let F := storedCapacitiesTapes 11 (H++storedCapacitiesMark::compact) []
  have allowed (symbol : StoredCapacitiesSymbol) (present : symbol ∈ H) : storedCapacitiesSave.accept (some symbol) = true := by
    obtain ⟨word,_,rfl⟩ := List.mem_map.mp present
    rfl
  have saved := storedCapacitiesSave.run (host := storedCapacitiesProgram) rfl H (storedCapacitiesMark::compact) F rfl allowed rfl
  have pending : storedCapacitiesSave.afterTapes H (storedCapacitiesMark::compact) F =
      storedCapacitiesTapes 11 compact H.reverse := by
    change Function.update (Function.update F (23 : Fin 24) ([]++H.reverse++F 23)) 11 compact = _
    have vacant : F 23 = [] := rfl
    rw [vacant,List.nil_append,List.append_nil]
    unfold F storedCapacitiesTapes storedCapacitiesPassive
    rw [Function.update_comm (by decide : (11 : Fin 24) ≠ 23),Function.update_idem,Function.update_idem]
  rw [pending] at saved
  exact saved

private noncomputable def storedCapacitiesPacketsRun {n : ℕ} (free : List (Fin n × Fin n)) (ceiling : List Bool) (supply : ℕ)
    (rows : List (BinaryWeightedPairRow (Fin n))) (header : List StoredCapacitiesSymbol) :
    let input := encodeSteinerUnaryWeightedCapacityPackets free ceiling supply rows
    let packets := steinerUnaryWeightedCapacityPacketsAnswer free ceiling supply rows
    StoredCapacitiesRun (storedCapacitiesCfg (some (.packets StoredCapacitiesPackets.main)) 11 input header)
      (storedCapacitiesCfg (some .writeBoundary) 19 packets header) (steinerUnaryWeightedCapacityPacketsTime input.length) := by
  let input := encodeSteinerUnaryWeightedCapacityPackets free ceiling supply rows
  let packets := steinerUnaryWeightedCapacityPacketsAnswer free ceiling supply rows
  let extra := storedCapacitiesPassive header
  have vacant (slot : Fin 17) : extra (storedCapacitiesPacketsSlots slot) = [] := by
    fin_cases slot <;> rfl
  have first := StackIndexEmbedding.mountedReturn_singleton storedCapacitiesPacketsSlots storedCapacitiesPacketsTag .writeBoundary
    extra vacant rfl (initList StoredCapacitiesPackets input) 11 input (.packets StoredCapacitiesPackets.main)
    storedCapacitiesInitial rfl rfl (fun _ => rfl)
  have last := StackIndexEmbedding.mountedReturn_singleton storedCapacitiesPacketsSlots storedCapacitiesPacketsTag .writeBoundary
    extra vacant rfl (haltList StoredCapacitiesPackets packets) 12 packets .writeBoundary storedCapacitiesInitial rfl rfl (fun _ => rfl)
  have run := StackIndexEmbedding.mountedReturn_run storedCapacitiesPacketsSlots storedCapacitiesPacketsTag .writeBoundary extra
    (base := StoredCapacitiesPackets.m) (host := storedCapacitiesProgram) (fun _ => rfl)
    (steinerUnaryWeightedCapacityPacketsMachine_run free ceiling supply rows)
  rw [first,last] at run
  exact run

private def storedCapacitiesRestoreRun (header packets : List StoredCapacitiesSymbol) :
    StoredCapacitiesRun (storedCapacitiesCfg (some .writeBoundary) 19 packets header.reverse)
      (storedCapacitiesCfg (some (.table StoredCapacitiesTable.main)) 19 (header++storedCapacitiesMark::packets) []) (header.length+2) := by
  have stamp : StoredCapacitiesRun (storedCapacitiesCfg (some .writeBoundary) 19 packets header.reverse)
      (storedCapacitiesCfg (some .restoreHeader) 19 (storedCapacitiesMark::packets) header.reverse) 1 := by
    refine storedCapacitiesOne ?_
    change some (TM2.stepAux (storedCapacitiesProgram .writeBoundary) storedCapacitiesInitial
      (storedCapacitiesTapes 19 packets header.reverse)) = _
    simp only [storedCapacitiesProgram,TM2.stepAux,storedCapacitiesTapes,Function.update_self,Function.update_idem]
    rfl
  let F := storedCapacitiesTapes 19 (storedCapacitiesMark::packets) header.reverse
  have moved := storedCapacitiesRestore.runAll (host := storedCapacitiesProgram) rfl header.reverse F rfl rfl
  have restored : storedCapacitiesRestore.afterTapes header.reverse [] F =
      storedCapacitiesTapes 19 (header++storedCapacitiesMark::packets) [] := by
    change Function.update (Function.update F (19 : Fin 24) ([]++header.reverse.reverse++F 19)) 23 [] = _
    have reply : F 19 = storedCapacitiesMark::packets := rfl
    rw [reply,List.nil_append,List.reverse_reverse]
    unfold F storedCapacitiesTapes storedCapacitiesPassive
    rw [Function.update_idem,Function.update_comm (by decide : (19 : Fin 24) ≠ 23),Function.update_idem]
  rw [restored,List.length_reverse] at moved
  change StoredCapacitiesRun (storedCapacitiesCfg (some .restoreHeader) 19 (storedCapacitiesMark::packets) header.reverse)
    (storedCapacitiesCfg (some (.table StoredCapacitiesTable.main)) 19 (header++storedCapacitiesMark::packets) []) (header.length+1) at moved
  have full := storedCapacitiesThen stamp moved
  simpa only [Nat.add_left_comm,Nat.add_comm] using full

private noncomputable def storedCapacitiesTableRun {n : ℕ} (free : List (Fin n × Fin n)) (ceiling : List Bool) (supply : ℕ)
    (rows : List (BinaryWeightedPairRow (Fin n))) :
    let input := encodeSteinerUnaryWeightedCapacityTable free ceiling supply rows
    let output := steinerUnaryWeightedCapacityTableAnswer free ceiling supply rows
    StoredCapacitiesRun (storedCapacitiesCfg (some (.table StoredCapacitiesTable.main)) 19 input [])
      (storedCapacitiesCfg (some .finish) 22 output []) (steinerUnaryWeightedCapacityTableTime input.length) := by
  let input := encodeSteinerUnaryWeightedCapacityTable free ceiling supply rows
  let output := steinerUnaryWeightedCapacityTableAnswer free ceiling supply rows
  let extra := storedCapacitiesPassive []
  have vacant (slot : Fin 23) : extra (storedCapacitiesTableSlots slot) = [] := by
    fin_cases slot <;> rfl
  have first := StackIndexEmbedding.mountedReturn_singleton storedCapacitiesTableSlots storedCapacitiesTableTag .finish
    extra vacant rfl (initList StoredCapacitiesTable input) 19 input (.table StoredCapacitiesTable.main)
    storedCapacitiesInitial rfl rfl (fun _ => rfl)
  have last := StackIndexEmbedding.mountedReturn_singleton storedCapacitiesTableSlots storedCapacitiesTableTag .finish
    extra vacant rfl (haltList StoredCapacitiesTable output) 22 output .finish storedCapacitiesInitial rfl rfl (fun _ => rfl)
  have run := StackIndexEmbedding.mountedReturn_run storedCapacitiesTableSlots storedCapacitiesTableTag .finish extra
    (base := StoredCapacitiesTable.m) (host := storedCapacitiesProgram) (fun _ => rfl)
    (steinerUnaryWeightedCapacityTableMachine_run free ceiling supply rows)
  rw [first,last] at run
  exact run

private def storedCapacitiesFinish (word : List StoredCapacitiesSymbol) :
    StoredCapacitiesRun (storedCapacitiesCfg (some .finish) 22 word [])
      (haltList steinerUnaryWeightedStoredCapacitiesMachine word) 1 := by
  refine storedCapacitiesOne ?_
  change some (⟨none,storedCapacitiesInitial,storedCapacitiesTapes 22 word []⟩ : steinerUnaryWeightedStoredCapacitiesMachine.Cfg) = _
  rw [storedCapacitiesPlain]
  rfl

/-- The compact frame expands by at most the existing quadratic request bound. -/
def steinerUnaryWeightedStoredCapacitiesFrameBound (size : ℕ) : ℕ := size+size*(2*size+6)

theorem steinerUnaryWeightedStoredCapacitiesFrame_length_le {n : ℕ} (free : List (Fin n × Fin n)) (ceiling : List Bool)
    (supply : ℕ) (rows : List (BinaryWeightedPairRow (Fin n))) :
    let raw := encodeSteinerUnaryWeightedStoredCapacities free ceiling supply rows
    (encodeSteinerUnaryWeightedCapacityTable free ceiling supply rows).length ≤ steinerUnaryWeightedStoredCapacitiesFrameBound raw.length := by
  let compact := encodeSteinerUnaryWeightedCapacityPackets free ceiling supply rows
  let packets := steinerUnaryWeightedCapacityPacketsAnswer free ceiling supply rows
  let X := (encodeSteinerUnaryWeightedStoredCapacities free ceiling supply rows).length
  have measure : X = (encodeSteinerUnaryWeightedCapacityVertexHeader n).length+compact.length+1 := by
    simp only [X,encodeSteinerUnaryWeightedStoredCapacities,compact,List.length_append,List.length_cons]
    omega
  have fits : compact.length ≤ X := by omega
  have output := (steinerUnaryWeightedCapacityPacketsAnswer_length_le free ceiling supply rows).trans
    (Nat.mul_le_mul fits (Nat.add_le_add_right (Nat.mul_le_mul_left 2 fits) 6))
  rw [storedCapacitiesExpanded]
  simp only [List.length_append,List.length_cons,steinerUnaryWeightedStoredCapacitiesFrameBound]
  change (encodeSteinerUnaryWeightedCapacityVertexHeader n).length+(packets.length+1) ≤ X+X*(2*X+6)
  change packets.length ≤ X*(2*X+6) at output
  omega

/-- The signed result uses at most twice the bounded expanded input length. -/
theorem steinerUnaryWeightedStoredCapacitiesAnswer_length_le {n : ℕ} (free : List (Fin n × Fin n)) (ceiling : List Bool)
    (supply : ℕ) (rows : List (BinaryWeightedPairRow (Fin n))) :
    let raw := encodeSteinerUnaryWeightedStoredCapacities free ceiling supply rows
    (steinerUnaryWeightedCapacityTableAnswer free ceiling supply rows).length ≤ 2*steinerUnaryWeightedStoredCapacitiesFrameBound raw.length :=
  (steinerUnaryWeightedCapacityTableAnswer_length_le free ceiling supply rows).trans
    (Nat.mul_le_mul_left 2 (steinerUnaryWeightedStoredCapacitiesFrame_length_le free ceiling supply rows))

private theorem storedCapacitiesPolynomial_mono (p : Polynomial ℕ) : Monotone p.eval := by
  intro a b le
  change p.eval a ≤ p.eval b
  rw [Polynomial.eval_eq_sum_range,Polynomial.eval_eq_sum_range]
  exact Finset.sum_le_sum (fun _ _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left le _))

/-- Compose the existing packet and table clocks with the length of the native handoff. -/
noncomputable def steinerUnaryWeightedStoredCapacitiesClock : Polynomial ℕ :=
  let X : Polynomial ℕ := Polynomial.X
  let Y := X+X*(Polynomial.C 2*X+Polynomial.C 6)
  steinerUnaryWeightedCapacityPacketsMachine_polytime.time+steinerUnaryWeightedCapacityTableMachine_polytime.time.comp Y+
    Polynomial.C 2*X+Polynomial.C 4

/-- Both native stages use the same current stored rows and return the exact signed capacities. -/
noncomputable def steinerUnaryWeightedStoredCapacitiesMachine_run {n : ℕ} (free : List (Fin n × Fin n))
    (ceiling : List Bool) (supply : ℕ) (rows : List (BinaryWeightedPairRow (Fin n))) :
    let raw := encodeSteinerUnaryWeightedStoredCapacities free ceiling supply rows
    TM2OutputsInTime steinerUnaryWeightedStoredCapacitiesMachine raw
      (some (steinerUnaryWeightedCapacityTableAnswer free ceiling supply rows)) (steinerUnaryWeightedStoredCapacitiesClock.eval raw.length) := by
  let raw := encodeSteinerUnaryWeightedStoredCapacities free ceiling supply rows
  let compact := encodeSteinerUnaryWeightedCapacityPackets free ceiling supply rows
  let packets := steinerUnaryWeightedCapacityPacketsAnswer free ceiling supply rows
  let expanded := encodeSteinerUnaryWeightedCapacityTable free ceiling supply rows
  let output := steinerUnaryWeightedCapacityTableAnswer free ceiling supply rows
  let H := encodeSteinerUnaryWeightedCapacityVertexHeader n
  let X := raw.length
  let Y := steinerUnaryWeightedStoredCapacitiesFrameBound X
  have start := storedCapacitiesSaveRun n compact
  have form := storedCapacitiesPacketsRun free ceiling supply rows H.reverse
  have header := storedCapacitiesRestoreRun H packets
  have evaluate := storedCapacitiesTableRun free ceiling supply rows
  have done := storedCapacitiesFinish output
  have expandedShape : expanded = H++storedCapacitiesMark::packets := storedCapacitiesExpanded free ceiling supply rows
  rw [← expandedShape] at header
  have run := storedCapacitiesThen (storedCapacitiesThen (storedCapacitiesThen (storedCapacitiesThen start form) header) evaluate) done
  have initial : initList steinerUnaryWeightedStoredCapacitiesMachine raw = storedCapacitiesCfg (some .saveHeader) 11 raw [] := by
    unfold storedCapacitiesCfg
    rw [storedCapacitiesPlain]
    rfl
  change EvalsToInTime _ (initList steinerUnaryWeightedStoredCapacitiesMachine raw) (some (haltList _ output)) _
  rw [initial]
  refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
  have measure : X = H.length+compact.length+1 := by
    change (H++storedCapacitiesMark::compact).length = _
    simp only [List.length_append,List.length_cons]
    omega
  let p := steinerUnaryWeightedCapacityPacketsMachine_polytime.time
  let q := steinerUnaryWeightedCapacityTableMachine_polytime.time
  have packetTime (size : ℕ) : p.eval size = steinerUnaryWeightedCapacityPacketsTime size := by
    simp only [p,steinerUnaryWeightedCapacityPacketsMachine_polytime,steinerUnaryWeightedCapacityPacketsTime,Polynomial.eval_add,
      Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X]
  have tableTime (size : ℕ) : q.eval size = steinerUnaryWeightedCapacityTableTime size := by
    simp only [q,steinerUnaryWeightedCapacityTableMachine_polytime,steinerUnaryWeightedCapacityTableTime,Polynomial.eval_add,
      Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X]
  have first : p.eval compact.length ≤ p.eval X := storedCapacitiesPolynomial_mono p (by omega)
  have second := storedCapacitiesPolynomial_mono q (steinerUnaryWeightedStoredCapacitiesFrame_length_le free ceiling supply rows)
  change q.eval expanded.length ≤ q.eval Y at second
  have clock : steinerUnaryWeightedStoredCapacitiesClock.eval X = p.eval X+q.eval Y+2*X+4 := by
    simp only [steinerUnaryWeightedStoredCapacitiesClock,p,q,Y,steinerUnaryWeightedStoredCapacitiesFrameBound,
      Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X,Polynomial.eval_comp]
  change H.length+1+steinerUnaryWeightedCapacityPacketsTime compact.length+(H.length+2)+
    steinerUnaryWeightedCapacityTableTime expanded.length+1 ≤ steinerUnaryWeightedStoredCapacitiesClock.eval X
  rw [← packetTime,← tableTime,clock]
  omega

/-- The exact signed table is computed natively in polynomial time from the compact input. -/
noncomputable def steinerUnaryWeightedStoredCapacitiesMachine_polytime :
    TM2ComputableInPolyTime
      (fun input : Σ n : ℕ, List (Fin n × Fin n) × List Bool × ℕ × List (BinaryWeightedPairRow (Fin n)) =>
        encodeSteinerUnaryWeightedStoredCapacities input.2.1 input.2.2.1 input.2.2.2.1 input.2.2.2.2)
      id (fun input => steinerUnaryWeightedCapacityTableAnswer input.2.1 input.2.2.1 input.2.2.2.1 input.2.2.2.2) where
  tm := steinerUnaryWeightedStoredCapacitiesMachine
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time := steinerUnaryWeightedStoredCapacitiesClock
  outputsFun input := by
    simpa only [Equiv.refl,id_eq,List.map_id_fun] using
      steinerUnaryWeightedStoredCapacitiesMachine_run input.2.1 input.2.2.1 input.2.2.2.1 input.2.2.2.2

end OnlineReachabilityPreservers
