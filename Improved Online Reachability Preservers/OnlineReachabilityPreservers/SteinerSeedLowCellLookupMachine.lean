import Mathlib.Data.Fin.VecNotation
import OnlineReachabilityPreservers.SteinerSeedEarlyLowCellsMachine
import OnlineReachabilityPreservers.SteinerStackMountedReturn
import OnlineReachabilityPreservers.SteinerUnaryRankedHistoryRowsMachine

/-! Read ordered draw positions from the low-first early field and retain the rest of the seed packet. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

abbrev SteinerSeedLowCellLookupSymbol := Unit ⊕ SteinerGraphSeedStartSymbol
private abbrev LookupSymbol := SteinerSeedLowCellLookupSymbol
private abbrev LookupChild := steinerUnaryRankedHistoryRowsMachine
private abbrev LookupChildSymbol := Unit ⊕ Option Bool

/-- View a cell table as one row with the exact seed indices as column addresses. -/
def steinerSeedLowCellLookupRequests (slots : List ℕ) : List SteinerRankedHistoryDraw :=
  slots.map fun slot => ⟨0,slot,[]⟩

private def seedLookupTagSymbol : LookupChildSymbol → LookupSymbol
  | .inl marker => .inl marker
  | .inr bit => .inr (steinerGraphSeedWordSymbol bit)

private def seedLookupReadSymbol : LookupSymbol → Option LookupChildSymbol
  | .inl marker => some (.inl marker)
  | .inr symbol => (steinerSeedWordSymbol? symbol).map Sum.inr

/-- Delimit the prepared addresses from the original seed packet. -/
def steinerSeedLowCellLookupQueryDivider : LookupSymbol := Sum.inr (Sum.inl ())
private def seedLookupEarlyDivider : LookupSymbol := Sum.inr steinerGraphSeedEarlyDivider
private def seedLookupRowDivider : LookupSymbol := Sum.inl ()
private def seedLookupZeroWidth : LookupSymbol := seedLookupTagSymbol (.inr none)

/-- The order-preserving unary address field used by the lookup machine. -/
def encodeSteinerSeedLowCellLookupAddresses (slots : List ℕ) : List SteinerSeedLowCellLookupSymbol :=
  (encodeSteinerUnaryRankedHistoryDraws (steinerSeedLowCellLookupRequests slots)).map seedLookupTagSymbol

private def seedLookupCells (cells : List (List Bool)) : List LookupSymbol :=
  (encodeSteinerSeedBinaryCells cells).map Sum.inr

/-- The addresses precede the unchanged successful low-first seed packet. -/
def encodeSteinerSeedLowCellLookup (cells : List (List Bool)) (suffix : List SteinerGraphSeedStartSymbol)
    (slots : List ℕ) : List LookupSymbol :=
  encodeSteinerSeedLowCellLookupAddresses slots++steinerSeedLowCellLookupQueryDivider::(seedLookupCells cells++seedLookupEarlyDivider::suffix.map Sum.inr)

/-- Prefix an already encoded successful seed packet with the requested addresses. -/
theorem encodeSteinerSeedLowCellLookup_packet (cells : List (List Bool)) (suffix : List SteinerGraphSeedStartSymbol)
    (slots : List ℕ) : encodeSteinerSeedLowCellLookup cells suffix slots =
      encodeSteinerSeedLowCellLookupAddresses slots++steinerSeedLowCellLookupQueryDivider::
        ((encodeSteinerSeedBinaryCells cells++steinerGraphSeedEarlyDivider::suffix).map Sum.inr) := by
  simp only [encodeSteinerSeedLowCellLookup,seedLookupCells,List.map_append,List.map_cons,seedLookupEarlyDivider]

/-- A missing cell yields the empty word, in the original requested position. -/
def steinerSeedLowCellLookupWords (cells : List (List Bool)) (slots : List ℕ) : List (List Bool) :=
  slots.map fun slot => cells[slot]?.getD []

private def seedLookupOutput (words : List (List Bool)) : List LookupSymbol :=
  (encodeSteinerUnaryForestHistoryBitScanRows (words.map fun word => (word,[]))).map seedLookupTagSymbol

/-- Replace the early field with the queried rows, keeping the exact divider and remainder. -/
def steinerSeedLowCellLookupAnswer (cells : List (List Bool)) (suffix : List SteinerGraphSeedStartSymbol)
    (slots : List ℕ) : List LookupSymbol :=
  seedLookupOutput (steinerSeedLowCellLookupWords cells slots)++seedLookupEarlyDivider::suffix.map Sum.inr

private theorem seedLookupWord (cells : List (List Bool)) (slot : ℕ) :
    steinerRankedHistoryCapacityWord cells 0 ⟨0,slot,[]⟩ = (cells[slot]?).getD [] := by
  change (encodeSteinerUnaryBitWordLookupOutput cells[slot+0*0]?).tail.filterMap id = _
  simp only [Nat.zero_mul,Nat.add_zero]
  cases cells[slot]? <;> simp [encodeSteinerUnaryBitWordLookupOutput,List.filterMap_map]

private theorem seedLookupOutput_eq (cells : List (List Bool)) (slots : List ℕ) :
    (steinerUnaryRankedHistoryRowsAnswer cells 0 (steinerSeedLowCellLookupRequests slots)).map seedLookupTagSymbol =
      seedLookupOutput (steinerSeedLowCellLookupWords cells slots) := by
  have rows : steinerRankedHistoryRows cells 0 (steinerSeedLowCellLookupRequests slots) =
      (steinerSeedLowCellLookupWords cells slots).map fun word => (word,[]) := by
    simp only [steinerRankedHistoryRows,steinerSeedLowCellLookupRequests,steinerSeedLowCellLookupWords,
      List.map_map,Function.comp_def,seedLookupWord]
  rw [steinerUnaryRankedHistoryRowsAnswer,rows,seedLookupOutput]

private theorem seedLookupRequests_clean (slots : List ℕ) : steinerSeedLowCellLookupQueryDivider ∉ encodeSteinerSeedLowCellLookupAddresses slots := by
  intro present
  obtain ⟨symbol,_,same⟩ := List.mem_map.mp present
  rcases symbol with _ | _ <;> cases same

private theorem seedLookupCells_clean (cells : List (List Bool)) : seedLookupEarlyDivider ∉ seedLookupCells cells := by
  intro present
  unfold seedLookupCells encodeSteinerSeedBinaryCells at present
  obtain ⟨symbol,member,same⟩ := List.mem_map.mp present
  obtain ⟨word,_,exactSymbol⟩ := List.mem_map.mp member
  rw [← exactSymbol] at same
  cases same

private instance : Fintype LookupChild.Λ := LookupChild.ΛFin
private instance : Fintype LookupChild.σ := LookupChild.σFin

private inductive SeedLookupMove where
  | saveRequests | saveCells | restoreRequests | restoreCells | saveResult | restoreResult
  deriving DecidableEq

private instance : Fintype SeedLookupMove where
  elems := {.saveRequests,.saveCells,.restoreRequests,.restoreCells,.saveResult,.restoreResult}
  complete move := by cases move <;> decide

private inductive SeedLookupLabel where
  | move (part : SeedLookupMove)
  | query (label : LookupChild.Λ)
  deriving Fintype

private abbrev SeedLookupRegister := Option LookupSymbol × LookupChild.σ
private abbrev SeedLookupCode := StackMachineTag.Program (Fin 20) LookupSymbol SeedLookupLabel SeedLookupRegister
private def seedLookupRegister (symbol : Option LookupSymbol) : SeedLookupRegister := (symbol,LookupChild.initialState)
private def seedLookupInitial : SeedLookupRegister := seedLookupRegister none

private def seedLookupSlots : Fin 17 ↪ Fin 20 := Fin.castLEEmb (by decide)

private def seedLookupTag : StackMachineTag LookupChildSymbol LookupSymbol LookupChild.Λ SeedLookupLabel
    LookupChild.σ SeedLookupRegister where
  writeSymbol := seedLookupTagSymbol
  readSymbol := seedLookupReadSymbol
  writeRegister r := (none,r)
  readRegister := Prod.snd
  writeLabel := .query
  read_written_symbol symbol := by cases symbol <;> rfl
  read_written_register _ := rfl

private def seedLookupTransfer (source destination : Fin 20) (apart : source ≠ destination)
    (delimiter : Option LookupSymbol) (insert : List LookupSymbol) (part : SeedLookupMove) (next : Option SeedLookupLabel) :
    StackPrefixMove (Fin 20) LookupSymbol SeedLookupLabel SeedLookupRegister where
  source := source
  destination := destination
  apart := apart
  delimiter := delimiter
  insert := insert
  again := .move part
  after := next
  initial := seedLookupInitial
  record := seedLookupRegister
  read := Prod.fst
  read_record _ := rfl

private def seedLookupMove : SeedLookupMove → StackPrefixMove (Fin 20) LookupSymbol SeedLookupLabel SeedLookupRegister
  | .saveRequests => seedLookupTransfer 17 18 (by decide) (some steinerSeedLowCellLookupQueryDivider) [] .saveRequests (some (.move .saveCells))
  | .saveCells => seedLookupTransfer 17 19 (by decide) (some seedLookupEarlyDivider) [] .saveCells (some (.move .restoreRequests))
  | .restoreRequests => seedLookupTransfer 18 0 (by decide) none [seedLookupRowDivider] .restoreRequests (some (.move .restoreCells))
  | .restoreCells => seedLookupTransfer 19 0 (by decide) none [seedLookupZeroWidth] .restoreCells (some (.query LookupChild.main))
  | .saveResult => seedLookupTransfer 16 18 (by decide) none [seedLookupEarlyDivider] .saveResult (some (.move .restoreResult))
  | .restoreResult => seedLookupTransfer 18 17 (by decide) none [] .restoreResult none

private def seedLookupProgram : SeedLookupLabel → SeedLookupCode
  | .move part => (seedLookupMove part).code
  | .query label => StackIndexEmbedding.statement seedLookupSlots
      (seedLookupTag.returningStatement (.move .saveResult) (LookupChild.m label))

/-- Reuse the native counted-table batch on the prepared seed cells and keep the packet suffix. -/
abbrev steinerSeedLowCellLookupMachine : FinTM2 where
  K := Fin 20
  k₀ := 17
  k₁ := 17
  Γ _ := LookupSymbol
  Λ := SeedLookupLabel
  σ := SeedLookupRegister
  m := seedLookupProgram
  main := .move .saveRequests
  initialState := seedLookupInitial

private def seedLookupTapes (fields : List (Fin 20 × List LookupSymbol)) : Fin 20 → List LookupSymbol :=
  fields.foldr (fun (slot,word) rest => Function.update rest slot word) (fun _ => [])

private def seedLookupCfg (label : Option SeedLookupLabel) (fields : List (Fin 20 × List LookupSymbol)) :
    steinerSeedLowCellLookupMachine.Cfg := ⟨label,seedLookupInitial,seedLookupTapes fields⟩

private abbrev SeedLookupRun (a b : steinerSeedLowCellLookupMachine.Cfg) (clock : ℕ) :=
  EvalsToInTime steinerSeedLowCellLookupMachine.step a (some b) clock

private def seedLookupThen {a b c : steinerSeedLowCellLookupMachine.Cfg} {x y : ℕ}
    (first : SeedLookupRun a b x) (second : SeedLookupRun b c y) : SeedLookupRun a c (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ first second

private def seedLookupSplit (phase : SeedLookupMove) (marker : LookupSymbol) (word tail : List LookupSymbol)
    (before after : List (Fin 20 × List LookupSymbol))
    (delimiter : (seedLookupMove phase).delimiter = some marker) (clean : marker ∉ word)
    (input : seedLookupTapes before (seedLookupMove phase).source = word++marker::tail)
    (ends : (seedLookupMove phase).afterTapes word (marker::tail) (seedLookupTapes before) = seedLookupTapes after)
    (init : (seedLookupMove phase).initial = seedLookupInitial) (start : (seedLookupMove phase).again = .move phase) :
    SeedLookupRun (seedLookupCfg (some (.move phase)) before) (seedLookupCfg (seedLookupMove phase).after after) (word.length+1) := by
  let move := seedLookupMove phase
  have allowed (symbol : LookupSymbol) (present : symbol ∈ word) : move.accept (some symbol) = true := by
    have distinct : symbol ≠ marker := fun same => clean (same ▸ present)
    simp [move,StackPrefixMove.accept,delimiter,distinct]
  have stop : move.accept (marker::tail).head? = false := by simp [move,StackPrefixMove.accept,delimiter]
  have on : seedLookupProgram move.again = move.code := by rw [show move.again = .move phase from start]; rfl
  have run := move.run (host := seedLookupProgram) on word (marker::tail) (seedLookupTapes before) input allowed stop
  rw [show move.afterTapes word (marker::tail) (seedLookupTapes before) = _ from ends,
    show move.initial = _ from init,show move.again = _ from start] at run
  exact run

private def seedLookupMoveAll (phase : SeedLookupMove) (word : List LookupSymbol)
    (before after : List (Fin 20 × List LookupSymbol))
    (delimiter : (seedLookupMove phase).delimiter = none)
    (input : seedLookupTapes before (seedLookupMove phase).source = word)
    (ends : (seedLookupMove phase).afterTapes word [] (seedLookupTapes before) = seedLookupTapes after)
    (init : (seedLookupMove phase).initial = seedLookupInitial) (start : (seedLookupMove phase).again = .move phase) :
    SeedLookupRun (seedLookupCfg (some (.move phase)) before) (seedLookupCfg (seedLookupMove phase).after after) (word.length+1) := by
  let move := seedLookupMove phase
  have on : seedLookupProgram move.again = move.code := by rw [show move.again = .move phase from start]; rfl
  have run := move.runAll (host := seedLookupProgram) on word (seedLookupTapes before) input delimiter
  rw [show move.afterTapes word [] (seedLookupTapes before) = _ from ends,
    show move.initial = _ from init,show move.again = _ from start] at run
  exact run

private def seedLookupChildIn (cells : List (List Bool)) (slots : List ℕ) :=
  encodeSteinerUnaryRankedHistoryRows cells 0 (steinerSeedLowCellLookupRequests slots)

private theorem seedLookupChildIn_eq (cells : List (List Bool)) (slots : List ℕ) :
    (seedLookupChildIn cells slots).map seedLookupTagSymbol =
      seedLookupZeroWidth::(seedLookupCells cells++seedLookupRowDivider::encodeSteinerSeedLowCellLookupAddresses slots) := by
  simp only [seedLookupChildIn,encodeSteinerUnaryRankedHistoryRows,encodeSteinerUnaryCountedCapacityCells,
    encodeSteinerSeedLowCellLookupAddresses,seedLookupCells,encodeSteinerSeedBinaryCells,List.map_append,List.map_map]
  rfl

private def seedLookupPrepare (cells : List (List Bool)) (suffix : List SteinerGraphSeedStartSymbol) (slots : List ℕ) :
    SeedLookupRun (seedLookupCfg (some (.move .saveRequests)) [(17,encodeSteinerSeedLowCellLookup cells suffix slots)])
      (seedLookupCfg (some (.query LookupChild.main)) [(0,(seedLookupChildIn cells slots).map seedLookupTagSymbol),(17,suffix.map Sum.inr)])
      (2*((encodeSteinerSeedLowCellLookupAddresses slots).length+(seedLookupCells cells).length)+4) := by
  let Q := encodeSteinerSeedLowCellLookupAddresses slots
  let C := seedLookupCells cells
  let T : List LookupSymbol := suffix.map Sum.inr
  let f₀ : List (Fin 20 × List LookupSymbol) := [(17,Q++steinerSeedLowCellLookupQueryDivider::(C++seedLookupEarlyDivider::T))]
  let f₁ : List (Fin 20 × List LookupSymbol) := [(17,C++seedLookupEarlyDivider::T),(18,Q.reverse)]
  let f₂ : List (Fin 20 × List LookupSymbol) := [(17,T),(18,Q.reverse),(19,C.reverse)]
  let f₃ : List (Fin 20 × List LookupSymbol) := [(0,seedLookupRowDivider::Q),(17,T),(19,C.reverse)]
  let f₄ : List (Fin 20 × List LookupSymbol) := [(0,seedLookupZeroWidth::(C++seedLookupRowDivider::Q)),(17,T)]
  have requests := seedLookupSplit .saveRequests steinerSeedLowCellLookupQueryDivider Q (C++seedLookupEarlyDivider::T)
    f₀ f₁ rfl (seedLookupRequests_clean slots) rfl (by
      change Function.update (Function.update (seedLookupTapes f₀) (18 : Fin 20) ([]++Q.reverse++[]))
        17 (C++seedLookupEarlyDivider::T) = _
      rw [List.nil_append,List.append_nil]
      funext i; fin_cases i <;> rfl) rfl rfl
  have data := seedLookupSplit .saveCells seedLookupEarlyDivider C T
    f₁ f₂ rfl (seedLookupCells_clean cells) rfl (by
      change Function.update (Function.update (seedLookupTapes f₁) (19 : Fin 20) ([]++C.reverse++[])) 17 T = _
      rw [List.nil_append,List.append_nil]
      funext i; fin_cases i <;> rfl) rfl rfl
  have feedRequests := seedLookupMoveAll .restoreRequests Q.reverse f₂ f₃ rfl rfl
    (by
      change Function.update (Function.update (seedLookupTapes f₂) (0 : Fin 20)
        ([seedLookupRowDivider]++Q.reverse.reverse++[])) 18 [] = _
      rw [List.reverse_reverse,List.append_nil]
      funext i; fin_cases i <;> rfl) rfl rfl
  have feedCells := seedLookupMoveAll .restoreCells C.reverse f₃ f₄ rfl rfl
    (by
      change Function.update (Function.update (seedLookupTapes f₃) (0 : Fin 20)
        ([seedLookupZeroWidth]++C.reverse.reverse++(seedLookupRowDivider::Q))) 19 [] = _
      rw [List.reverse_reverse]
      funext i; fin_cases i <;> rfl) rfl rfl
  have run := seedLookupThen (seedLookupThen (seedLookupThen requests data) feedRequests) feedCells
  rw [seedLookupChildIn_eq]
  refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
  change Q.length+1+(C.length+1)+(Q.reverse.length+1)+(C.reverse.length+1) ≤ 2*(Q.length+C.length)+4
  simp only [List.length_reverse]
  omega

private noncomputable def seedLookupQuery (cells : List (List Bool)) (suffix : List SteinerGraphSeedStartSymbol) (slots : List ℕ) :
    let raw := seedLookupChildIn cells slots
    let suffixWord : List LookupSymbol := suffix.map Sum.inr
    let answer := seedLookupOutput (steinerSeedLowCellLookupWords cells slots)
    SeedLookupRun (seedLookupCfg (some (.query LookupChild.main)) [(0,raw.map seedLookupTagSymbol),(17,suffixWord)])
      (seedLookupCfg (some (.move .saveResult)) [(16,answer),(17,suffixWord)])
      (steinerUnaryRankedHistoryRowsClock.eval raw.length) := by
  let raw := seedLookupChildIn cells slots
  let reply := steinerUnaryRankedHistoryRowsAnswer cells 0 (steinerSeedLowCellLookupRequests slots)
  let tail : List LookupSymbol := suffix.map Sum.inr
  let passive := seedLookupTapes [(17,tail)]
  let returned := SeedLookupLabel.move SeedLookupMove.saveResult
  have spare (slot : Fin 17) : passive (seedLookupSlots slot) = [] := by
    fin_cases slot <;> rfl
  have entered := StackIndexEmbedding.mountedReturn_mappedSingleton seedLookupSlots seedLookupTag returned passive spare
    (initList LookupChild raw) 0 raw (.query LookupChild.main) seedLookupInitial rfl rfl (fun _ => rfl)
  have left := StackIndexEmbedding.mountedReturn_mappedSingleton seedLookupSlots seedLookupTag returned passive spare
    (haltList LookupChild reply) 16 reply returned seedLookupInitial rfl rfl (fun _ => rfl)
  have child : TM2OutputsInTime LookupChild raw (some reply) (steinerUnaryRankedHistoryRowsClock.eval raw.length) :=
    steinerUnaryRankedHistoryRowsMachine_run cells 0 (steinerSeedLowCellLookupRequests slots)
  have run := StackIndexEmbedding.mountedReturn_run seedLookupSlots seedLookupTag returned passive
    (base := LookupChild.m) (host := seedLookupProgram) (fun _ => rfl) child
  rw [entered,left] at run
  change SeedLookupRun (seedLookupCfg (some (.query LookupChild.main)) [(0,raw.map seedLookupTagSymbol),(17,tail)])
    (seedLookupCfg (some (.move .saveResult)) [(16,reply.map seedLookupTagSymbol),(17,tail)]) _ at run
  rw [show reply.map seedLookupTagSymbol = seedLookupOutput (steinerSeedLowCellLookupWords cells slots) from
    seedLookupOutput_eq cells slots] at run
  exact run

private def seedLookupFinish (word tail : List LookupSymbol) :
    SeedLookupRun (seedLookupCfg (some (.move .saveResult)) [(16,word),(17,tail)])
      (seedLookupCfg none [(17,word++seedLookupEarlyDivider::tail)]) (2*word.length+3) := by
  let mid : List (Fin 20 × List LookupSymbol) := [(17,tail),(18,seedLookupEarlyDivider::word.reverse)]
  have save := seedLookupMoveAll .saveResult word [(16,word),(17,tail)] mid rfl rfl
    (by
      change Function.update (Function.update (seedLookupTapes [(16,word),(17,tail)]) (18 : Fin 20)
        ([seedLookupEarlyDivider]++word.reverse++[])) 16 [] = _
      rw [List.append_nil]
      funext i; fin_cases i <;> rfl) rfl rfl
  have finish := seedLookupMoveAll .restoreResult (seedLookupEarlyDivider::word.reverse) mid
    [(17,word++seedLookupEarlyDivider::tail)] rfl rfl (by
      change Function.update (Function.update (seedLookupTapes mid) (17 : Fin 20)
        ([]++(seedLookupEarlyDivider::word.reverse).reverse++tail)) 18 [] = _
      rw [List.nil_append,List.reverse_cons,List.reverse_reverse,List.append_assoc,List.singleton_append]
      funext i; fin_cases i <;> rfl) rfl rfl
  have run := seedLookupThen save finish
  refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
  simp only [List.length_cons,List.length_reverse]
  omega

private theorem seedLookupPolyMono (p : Polynomial ℕ) : Monotone p.eval := by
  intro small big order
  change p.eval small ≤ p.eval big
  rw [Polynomial.eval_eq_sum_range,Polynomial.eval_eq_sum_range]
  exact Finset.sum_le_sum (fun _ _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left order _))

/-- The framing passes and the row batch are polynomial in the supplied query and packet length. -/
noncomputable def steinerSeedLowCellLookupClock : Polynomial ℕ :=
  steinerUnaryRankedHistoryRowsClock+Polynomial.C 2*Polynomial.X+
    Polynomial.C 2*steinerUnaryRankedHistoryRowsFrame+Polynomial.C 7

/-- The query output and the preserved suffix fit together in this polynomial frame. -/
noncomputable def steinerSeedLowCellLookupFrame : Polynomial ℕ :=
  steinerUnaryRankedHistoryRowsFrame+Polynomial.X+Polynomial.C 1

theorem steinerSeedLowCellLookupAnswer_length_le (cells : List (List Bool)) (suffix : List SteinerGraphSeedStartSymbol)
    (slots : List ℕ) : (steinerSeedLowCellLookupAnswer cells suffix slots).length ≤
      steinerSeedLowCellLookupFrame.eval (encodeSteinerSeedLowCellLookup cells suffix slots).length := by
  let raw := seedLookupChildIn cells slots
  let input := encodeSteinerSeedLowCellLookup cells suffix slots
  have childLength := congrArg List.length (seedLookupChildIn_eq cells slots)
  rw [List.length_map] at childLength
  simp only [List.length_cons,List.length_append] at childLength
  change raw.length = _ at childLength
  have inputLength : input.length = raw.length+suffix.length := by
    simp only [input,encodeSteinerSeedLowCellLookup,List.length_append,List.length_cons,List.length_map]
    omega
  have query := steinerUnaryRankedHistoryRowsAnswer_length_le cells 0 (steinerSeedLowCellLookupRequests slots)
  rw [← List.length_map seedLookupTagSymbol,seedLookupOutput_eq] at query
  change _ ≤ steinerUnaryRankedHistoryRowsFrame.eval raw.length at query
  have fits : steinerUnaryRankedHistoryRowsFrame.eval raw.length ≤ steinerUnaryRankedHistoryRowsFrame.eval input.length :=
    seedLookupPolyMono _ (by omega)
  change _ ≤ steinerSeedLowCellLookupFrame.eval input.length
  simp only [steinerSeedLowCellLookupAnswer,steinerSeedLowCellLookupFrame,List.length_append,List.length_cons,List.length_map,
    Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_C]
  omega

/-- The native program reads every requested cell in order and leaves the later seed fields byte for byte. -/
noncomputable def steinerSeedLowCellLookupMachine_run (cells : List (List Bool)) (suffix : List SteinerGraphSeedStartSymbol)
    (slots : List ℕ) :
    let input := encodeSteinerSeedLowCellLookup cells suffix slots
    TM2OutputsInTime steinerSeedLowCellLookupMachine input
      (some (steinerSeedLowCellLookupAnswer cells suffix slots)) (steinerSeedLowCellLookupClock.eval input.length) := by
  let input := encodeSteinerSeedLowCellLookup cells suffix slots
  let tail : List LookupSymbol := suffix.map Sum.inr
  let word := seedLookupOutput (steinerSeedLowCellLookupWords cells slots)
  let raw := seedLookupChildIn cells slots
  have childLength := congrArg List.length (seedLookupChildIn_eq cells slots)
  rw [List.length_map] at childLength
  simp only [List.length_cons,List.length_append] at childLength
  have inputLength : input.length = (encodeSteinerSeedLowCellLookupAddresses slots).length+(seedLookupCells cells).length+suffix.length+2 := by
    simp only [input,encodeSteinerSeedLowCellLookup,List.length_append,List.length_cons,List.length_map]
    omega
  have fits : raw.length ≤ input.length := by change raw.length = _ at childLength; omega
  have childFrame := steinerUnaryRankedHistoryRowsAnswer_length_le cells 0 (steinerSeedLowCellLookupRequests slots)
  rw [← List.length_map seedLookupTagSymbol,seedLookupOutput_eq] at childFrame
  have frame : word.length ≤ steinerUnaryRankedHistoryRowsFrame.eval input.length :=
    childFrame.trans (seedLookupPolyMono _ fits)
  have clock : steinerUnaryRankedHistoryRowsClock.eval raw.length ≤ steinerUnaryRankedHistoryRowsClock.eval input.length :=
    seedLookupPolyMono _ fits
  have prepare := seedLookupPrepare cells suffix slots
  have query := seedLookupQuery cells suffix slots
  have finish := seedLookupFinish word tail
  have all := seedLookupThen (seedLookupThen prepare query) finish
  have first : seedLookupCfg (some (.move .saveRequests)) [(17,input)] = initList steinerSeedLowCellLookupMachine input := by
    apply congrArg (TM2.Cfg.mk (some (SeedLookupLabel.move .saveRequests)) seedLookupInitial)
    funext i; fin_cases i <;> rfl
  have last : seedLookupCfg none [(17,word++seedLookupEarlyDivider::tail)] = haltList steinerSeedLowCellLookupMachine
      (steinerSeedLowCellLookupAnswer cells suffix slots) := by
    apply congrArg (TM2.Cfg.mk none seedLookupInitial)
    funext i; fin_cases i <;> rfl
  change SeedLookupRun (seedLookupCfg (some (.move .saveRequests)) [(17,input)])
    (seedLookupCfg none [(17,word++seedLookupEarlyDivider::tail)]) _ at all
  rw [first,last] at all
  refine ⟨all.toEvalsTo,all.steps_le_m.trans ?_⟩
  change 2*((encodeSteinerSeedLowCellLookupAddresses slots).length+(seedLookupCells cells).length)+4+
    steinerUnaryRankedHistoryRowsClock.eval raw.length+(2*word.length+3) ≤ steinerSeedLowCellLookupClock.eval input.length
  simp only [steinerSeedLowCellLookupClock,Polynomial.eval_add,Polynomial.eval_C,Polynomial.eval_X,Polynomial.eval_mul]
  omega

noncomputable def steinerSeedLowCellLookupMachine_polytime :
    TM2ComputableInPolyTime
      (fun input : List (List Bool) × List SteinerGraphSeedStartSymbol × List ℕ =>
        encodeSteinerSeedLowCellLookup input.1 input.2.1 input.2.2)
      id (fun input => steinerSeedLowCellLookupAnswer input.1 input.2.1 input.2.2) where
  tm := steinerSeedLowCellLookupMachine
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time := steinerSeedLowCellLookupClock
  outputsFun input := by
    simpa only [Equiv.refl,id_eq,List.map_id_fun] using steinerSeedLowCellLookupMachine_run input.1 input.2.1 input.2.2

end OnlineReachabilityPreservers
