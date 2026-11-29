import Mathlib.Data.Fin.VecNotation
import OnlineReachabilityPreservers.SteinerUnaryForestOriginalCapacityCellsMachine
import OnlineReachabilityPreservers.SteinerUnaryLoadAddressMachine

/-! Read a row-major capacity cell from the native count-and-cells representation. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev CountedCapacitySymbol := Option Bool
private abbrev countedCapacityTallies (n : ℕ) := List.replicate n (some true : CountedCapacitySymbol)

/-- The unary vertex count precedes the ordered low-first capacity cells. -/
def encodeSteinerUnaryCountedCapacityCells (cells : List (List Bool)) (size : ℕ) : List (Option Bool) :=
  countedCapacityTallies size++none::encodeSteinerUnaryBitCells cells

/-- Prepend the two unary query ranks to the counted table. -/
def encodeSteinerUnaryCountedCapacityRead (cells : List (List Bool)) (size row column : ℕ) : List (Option Bool) :=
  countedCapacityTallies row++none::(countedCapacityTallies column++none::encodeSteinerUnaryCountedCapacityCells cells size)

/-- The answer is the exact selected word, including a marker for a present empty word. -/
abbrev steinerUnaryCountedCapacityReadAnswer := steinerUnaryLoadAddressAnswer

/-- The original-trace capacity stage already supplies the exact counted table. -/
theorem steinerUnaryForestOriginalCapacityCellsAnswer_counted {n : ℕ} (h : ℕ)
    (graph arrivals : List (Fin n × Fin n)) :
    steinerUnaryForestOriginalCapacityCellsAnswer h graph arrivals =
      (encodeSteinerUnaryCountedCapacityCells (steinerForestIntrinsicCapacityCells graph.toFinset h arrivals)
        (steinerForestNetworkSize n h)).map steinerGraphSeedWordSymbol :=
  steinerUnaryForestOriginalCapacityCellsAnswer_parts h graph arrivals

/-- A copied forest pair always selects a present word with precisely the clipped original capacity. -/
theorem steinerUnaryCountedCapacityReadAnswer_copied {n : ℕ} (G : Arcs (Fin n)) (h : ℕ)
    (arrivals : List (Fin n × Fin n)) (edge : HeightForestVertex (Fin n) h × HeightForestVertex (Fin n) h) :
    let labels := steinerForestNetworkIndex n h
    let key := (labels.prodCongr labels) (forestNetworkCopy.prodMap forestNetworkCopy edge)
    let scale := forestScale G h
    ∃ word : List Bool,
      steinerUnaryCountedCapacityReadAnswer (steinerForestIntrinsicCapacityCells G h arrivals)
        (steinerForestNetworkSize n h) key.1.val key.2.val = none::word.map some ∧
      binaryWordValue word = min (forestMetricUnits G (forestFractionalRun G h arrivals).1 scale edge) scale := by
  let labels := steinerForestNetworkIndex n h
  let key := (labels.prodCongr labels) (forestNetworkCopy.prodMap forestNetworkCopy edge)
  let cells := steinerForestIntrinsicCapacityCells G h arrivals
  let index := key.2.val+(steinerForestNetworkSize n h)*key.1.val
  let units := min (forestMetricUnits G (forestFractionalRun G h arrivals).1 (forestScale G h) edge) (forestScale G h)
  have exactCell : (cells[index]?).map binaryWordValue = some units :=
    steinerForestIntrinsicCapacityCells_copied G h arrivals edge
  change ∃ word, encodeSteinerUnaryBitWordLookupOutput cells[index]? = none::word.map some ∧
    binaryWordValue word = units
  cases found : cells[index]? with
  | none => rw [found] at exactCell; contradiction
  | some word =>
    rw [found] at exactCell
    exact ⟨word,rfl,Option.some.inj exactCell⟩

private abbrev CountedCapacityRead := steinerUnaryLoadAddressMachine
private instance : Fintype CountedCapacityRead.Λ := CountedCapacityRead.ΛFin
private instance : Fintype CountedCapacityRead.σ := CountedCapacityRead.σFin

private inductive CountedCapacityMove where
  | readRow | readColumn | readSize | feedColumn | feedRow | feedSize
  deriving DecidableEq

private instance : Fintype CountedCapacityMove where
  elems := {.readRow,.readColumn,.readSize,.feedColumn,.feedRow,.feedSize}
  complete := by intro part; cases part <;> simp

private inductive CountedCapacityLabel where
  | move (part : CountedCapacityMove) | markColumn | read (state : CountedCapacityRead.Λ) | finish
  deriving Fintype

private abbrev CountedCapacityRegister := Option CountedCapacitySymbol × CountedCapacityRead.σ
private abbrev CountedCapacityCode := StackMachineTag.Program (Fin 12) CountedCapacitySymbol CountedCapacityLabel CountedCapacityRegister
private def countedCapacityRegister (seen : Option CountedCapacitySymbol) : CountedCapacityRegister :=
  (seen,CountedCapacityRead.initialState)
private def countedCapacityInitial := countedCapacityRegister none

private def countedCapacityChildSlots : Fin 9 ↪ Fin 12 := Fin.castLEEmb (by decide)

private def countedCapacityReadTag : StackMachineTag CountedCapacitySymbol CountedCapacitySymbol
    CountedCapacityRead.Λ CountedCapacityLabel CountedCapacityRead.σ CountedCapacityRegister where
  writeSymbol := id
  readSymbol := some
  writeLabel := .read
  writeRegister r := (none,r)
  readRegister := Prod.snd
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def countedCapacityMove (source destination : Fin 12) (apart : source ≠ destination)
    (delimiter : Option CountedCapacitySymbol) (inserted : List CountedCapacitySymbol)
    (part : CountedCapacityMove) (after : CountedCapacityLabel) :
    StackPrefixMove (Fin 12) CountedCapacitySymbol CountedCapacityLabel CountedCapacityRegister where
  source := source
  destination := destination
  apart := apart
  delimiter := delimiter
  insert := inserted
  again := .move part
  after := some after
  initial := countedCapacityInitial
  record := countedCapacityRegister
  read := Prod.fst
  read_record _ := rfl

private def countedCapacityTransfer : CountedCapacityMove →
    StackPrefixMove (Fin 12) CountedCapacitySymbol CountedCapacityLabel CountedCapacityRegister
  | .readRow => countedCapacityMove 0 9 (by decide) (some none) [] .readRow (.move .readColumn)
  | .readColumn => countedCapacityMove 0 10 (by decide) (some none) [] .readColumn (.move .readSize)
  | .readSize => countedCapacityMove 0 11 (by decide) (some none) [] .readSize .markColumn
  | .feedColumn => countedCapacityMove 10 0 (by decide) none [some false,none] .feedColumn (.move .feedRow)
  | .feedRow => countedCapacityMove 9 0 (by decide) none [some false] .feedRow (.move .feedSize)
  | .feedSize => countedCapacityMove 11 0 (by decide) none [] .feedSize (.read CountedCapacityRead.main)

private def countedCapacityProgram : CountedCapacityLabel → CountedCapacityCode
  | .move part => (countedCapacityTransfer part).code
  | .markColumn => push 0 (fun _ => none) (load (fun _ => countedCapacityInitial) (goto fun _ => .move .feedColumn))
  | .read state => StackIndexEmbedding.statement countedCapacityChildSlots
      (countedCapacityReadTag.returningStatement .finish (CountedCapacityRead.m state))
  | .finish => load (fun _ => countedCapacityInitial) halt

/-- Reframe the supplied count and ranks for the existing exact row-major reader. -/
abbrev steinerUnaryCountedCapacityReadMachine : FinTM2 where
  K := Fin 12
  k₀ := 0
  k₁ := 0
  Γ _ := CountedCapacitySymbol
  Λ := CountedCapacityLabel
  σ := CountedCapacityRegister
  m := countedCapacityProgram
  main := .move .readRow
  initialState := countedCapacityInitial

private def countedCapacityTapes (live row column size : List CountedCapacitySymbol) : Fin 12 → List CountedCapacitySymbol :=
  ![live,[],[],[],[],[],[],[],[],row,column,size]

private def countedCapacityCfg (label : Option CountedCapacityLabel) (tapes : Fin 12 → List CountedCapacitySymbol) :
    steinerUnaryCountedCapacityReadMachine.Cfg := ⟨label,countedCapacityInitial,tapes⟩

private abbrev CountedCapacityRun (a b : steinerUnaryCountedCapacityReadMachine.Cfg) (clock : ℕ) :=
  EvalsToInTime steinerUnaryCountedCapacityReadMachine.step a (some b) clock

private def countedCapacityOne {a b : steinerUnaryCountedCapacityReadMachine.Cfg}
    (transition : steinerUnaryCountedCapacityReadMachine.step a = some b) : CountedCapacityRun a b 1 :=
  ⟨⟨1,transition⟩,le_rfl⟩

private def countedCapacityThen {a b c : steinerUnaryCountedCapacityReadMachine.Cfg} {x y : ℕ}
    (first : CountedCapacityRun a b x) (next : CountedCapacityRun b c y) : CountedCapacityRun a c (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ first next

private def countedCapacityArchive
    (part : StackPrefixMove (Fin 12) CountedCapacitySymbol CountedCapacityLabel CountedCapacityRegister)
    (on : countedCapacityProgram part.again = part.code) (n : ℕ) (suffix : List CountedCapacitySymbol)
    (before after : Fin 12 → List CountedCapacitySymbol)
    (field : before part.source = countedCapacityTallies n++none::suffix) (marker : part.delimiter = some none)
    (arrangement : part.afterTapes (countedCapacityTallies n) (none::suffix) before = after)
    (initial : part.initial = countedCapacityInitial) :
    CountedCapacityRun (countedCapacityCfg (some part.again) before) (countedCapacityCfg part.after after) (n+1) := by
  have accept : part.accept (some (some true)) = true := by simp [StackPrefixMove.accept,marker]
  have stop : part.accept (none::suffix).head? = false := by simp [StackPrefixMove.accept,marker]
  have run := part.runUnary (host := countedCapacityProgram) on (some true) n (none::suffix) before field accept stop
  rw [arrangement,initial] at run
  exact run

private def countedCapacityEmit
    (part : StackPrefixMove (Fin 12) CountedCapacitySymbol CountedCapacityLabel CountedCapacityRegister)
    (on : countedCapacityProgram part.again = part.code) (n : ℕ) (before after : Fin 12 → List CountedCapacitySymbol)
    (field : before part.source = countedCapacityTallies n) (marker : part.delimiter = none)
    (arrangement : part.afterTapes (countedCapacityTallies n) [] before = after)
    (initial : part.initial = countedCapacityInitial) :
    CountedCapacityRun (countedCapacityCfg (some part.again) before) (countedCapacityCfg part.after after) (n+1) := by
  have run := part.runAll (host := countedCapacityProgram) on (countedCapacityTallies n) before field marker
  rw [arrangement,initial,List.length_replicate] at run
  exact run

private def countedCapacitySplit (cells : List (List Bool)) (size row column : ℕ) :
    CountedCapacityRun
      (countedCapacityCfg (some (.move .readRow)) (countedCapacityTapes (encodeSteinerUnaryCountedCapacityRead cells size row column) [] [] []))
      (countedCapacityCfg (some .markColumn) (countedCapacityTapes (encodeSteinerUnaryBitCells cells)
        (countedCapacityTallies row) (countedCapacityTallies column) (countedCapacityTallies size)))
      (row+column+size+3) := by
  let data := encodeSteinerUnaryBitCells cells
  let sizeWord := countedCapacityTallies size++none::data
  let colWord := countedCapacityTallies column++none::sizeWord
  let raw := countedCapacityTallies row++none::colWord
  let start := countedCapacityTapes raw [] [] []
  let fromRow := countedCapacityTapes colWord (countedCapacityTallies row) [] []
  let fromColumn := countedCapacityTapes sizeWord (countedCapacityTallies row) (countedCapacityTallies column) []
  let fromSize := countedCapacityTapes data (countedCapacityTallies row) (countedCapacityTallies column) (countedCapacityTallies size)
  let readRow := countedCapacityTransfer .readRow
  let readColumn := countedCapacityTransfer .readColumn
  let readSize := countedCapacityTransfer .readSize
  have rowShape : readRow.afterTapes (countedCapacityTallies row) (none::colWord) start = fromRow := by
    change Function.update (Function.update start (9 : Fin 12) ([]++(countedCapacityTallies row).reverse++start 9)) 0 colWord = _
    have empty : start 9 = [] := rfl
    rw [empty,List.reverse_replicate,List.nil_append,List.append_nil]
    funext slot
    fin_cases slot <;> rfl
  have colShape : readColumn.afterTapes (countedCapacityTallies column) (none::sizeWord) fromRow = fromColumn := by
    change Function.update (Function.update fromRow (10 : Fin 12) ([]++(countedCapacityTallies column).reverse++fromRow 10)) 0 sizeWord = _
    have empty : fromRow 10 = [] := rfl
    rw [empty,List.reverse_replicate,List.nil_append,List.append_nil]
    funext slot
    fin_cases slot <;> rfl
  have sizeShape : readSize.afterTapes (countedCapacityTallies size) (none::data) fromColumn = fromSize := by
    change Function.update (Function.update fromColumn (11 : Fin 12) ([]++(countedCapacityTallies size).reverse++fromColumn 11)) 0 data = _
    have empty : fromColumn 11 = [] := rfl
    rw [empty,List.reverse_replicate,List.nil_append,List.append_nil]
    funext slot
    fin_cases slot <;> rfl
  have first := countedCapacityArchive readRow rfl row colWord start fromRow rfl rfl rowShape rfl
  have second := countedCapacityArchive readColumn rfl column sizeWord fromRow fromColumn rfl rfl colShape rfl
  have third := countedCapacityArchive readSize rfl size data fromColumn fromSize rfl rfl sizeShape rfl
  have run := countedCapacityThen (countedCapacityThen first second) third
  exact ⟨run.toEvalsTo,run.steps_le_m.trans (by omega)⟩

private theorem countedCapacityPacked_parts (cells : List (List Bool)) (size row column : ℕ) :
    encodeSteinerUnaryLoadAddress cells size row column =
      countedCapacityTallies size++some false::(countedCapacityTallies row++some false::none::
        (countedCapacityTallies column++none::encodeSteinerUnaryBitCells cells)) := by
  change (([size,row].flatMap (fun n => List.replicate n true++[false])).map some)++
    none::encodeSteinerUnaryBitWordLookup cells column = _
  simp only [encodeSteinerUnaryBitWordLookup,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.map_append,
    List.map_cons,List.map_nil,List.map_replicate,List.cons_append,List.append_assoc,List.nil_append]

private def countedCapacityPrepare (cells : List (List Bool)) (size row column : ℕ) :
    CountedCapacityRun
      (countedCapacityCfg (some .markColumn) (countedCapacityTapes (encodeSteinerUnaryBitCells cells)
        (countedCapacityTallies row) (countedCapacityTallies column) (countedCapacityTallies size)))
      (countedCapacityCfg (some (.read CountedCapacityRead.main))
        (countedCapacityTapes (encodeSteinerUnaryLoadAddress cells size row column) [] [] []))
      (row+column+size+4) := by
  let data := encodeSteinerUnaryBitCells cells
  let start := countedCapacityTapes data (countedCapacityTallies row) (countedCapacityTallies column) (countedCapacityTallies size)
  let marked := countedCapacityTapes (none::data) (countedCapacityTallies row) (countedCapacityTallies column) (countedCapacityTallies size)
  let colWord := some false::none::(countedCapacityTallies column++none::data)
  let colTape := countedCapacityTapes colWord (countedCapacityTallies row) [] (countedCapacityTallies size)
  let rowWord := some false::(countedCapacityTallies row++colWord)
  let rowTape := countedCapacityTapes rowWord [] [] (countedCapacityTallies size)
  let ready := countedCapacityTapes (encodeSteinerUnaryLoadAddress cells size row column) [] [] []
  let feedColumn := countedCapacityTransfer .feedColumn
  let feedRow := countedCapacityTransfer .feedRow
  let feedSize := countedCapacityTransfer .feedSize
  have mark : CountedCapacityRun (countedCapacityCfg (some .markColumn) start)
      (countedCapacityCfg (some (.move .feedColumn)) marked) 1 := by
    apply countedCapacityOne
    change some (TM2.stepAux (countedCapacityProgram .markColumn) countedCapacityInitial start) = _
    apply congrArg some
    apply congrArg (TM2.Cfg.mk (some (CountedCapacityLabel.move .feedColumn)) countedCapacityInitial)
    funext slot
    fin_cases slot <;> rfl
  have colShape : feedColumn.afterTapes (countedCapacityTallies column) [] marked = colTape := by
    change Function.update (Function.update marked (0 : Fin 12)
      ([some false,none]++(countedCapacityTallies column).reverse++marked 0)) 10 [] = _
    have there : marked 0 = none::data := rfl
    rw [there,List.reverse_replicate]
    funext slot
    fin_cases slot <;> rfl
  have rowShape : feedRow.afterTapes (countedCapacityTallies row) [] colTape = rowTape := by
    change Function.update (Function.update colTape (0 : Fin 12)
      ([some false]++(countedCapacityTallies row).reverse++colTape 0)) 9 [] = _
    have there : colTape 0 = colWord := rfl
    rw [there,List.reverse_replicate]
    funext slot
    fin_cases slot <;> rfl
  have sizeShape : feedSize.afterTapes (countedCapacityTallies size) [] rowTape = ready := by
    change Function.update (Function.update rowTape (0 : Fin 12) ([]++(countedCapacityTallies size).reverse++rowTape 0)) 11 [] = _
    have there : rowTape 0 = rowWord := rfl
    rw [there,List.reverse_replicate,List.nil_append]
    have frame : countedCapacityTallies size++rowWord = encodeSteinerUnaryLoadAddress cells size row column :=
      (countedCapacityPacked_parts cells size row column).symm
    rw [frame]
    funext slot
    fin_cases slot <;> rfl
  have first := countedCapacityEmit feedColumn rfl column marked colTape rfl rfl colShape rfl
  have second := countedCapacityEmit feedRow rfl row colTape rowTape rfl rfl rowShape rfl
  have third := countedCapacityEmit feedSize rfl size rowTape ready rfl rfl sizeShape rfl
  have run := countedCapacityThen (countedCapacityThen (countedCapacityThen mark first) second) third
  exact ⟨run.toEvalsTo,run.steps_le_m.trans (by omega)⟩

private noncomputable def countedCapacityChildClock := steinerUnaryLoadAddressMachine_polytime.time

private noncomputable def countedCapacityReadRun (cells : List (List Bool)) (size row column : ℕ) :
    let packed := encodeSteinerUnaryLoadAddress cells size row column
    let output := steinerUnaryCountedCapacityReadAnswer cells size row column
    CountedCapacityRun (countedCapacityCfg (some (.read CountedCapacityRead.main)) (countedCapacityTapes packed [] [] []))
      (countedCapacityCfg (some .finish) (countedCapacityTapes output [] [] [])) (countedCapacityChildClock.eval packed.length) := by
  let packed := encodeSteinerUnaryLoadAddress cells size row column
  let output := steinerUnaryCountedCapacityReadAnswer cells size row column
  let extra : Fin 12 → List CountedCapacitySymbol := fun _ => []
  have spare (slot : Fin 9) : extra (countedCapacityChildSlots slot) = [] := rfl
  have first := StackIndexEmbedding.mountedReturn_singleton countedCapacityChildSlots countedCapacityReadTag .finish
    extra spare rfl (initList CountedCapacityRead packed) 0 packed (.read CountedCapacityRead.main)
    countedCapacityInitial rfl rfl (fun _ => rfl)
  have last := StackIndexEmbedding.mountedReturn_singleton countedCapacityChildSlots countedCapacityReadTag .finish
    extra spare rfl (haltList CountedCapacityRead output) 0 output .finish countedCapacityInitial rfl rfl (fun _ => rfl)
  have child : TM2OutputsInTime CountedCapacityRead packed (some output) (countedCapacityChildClock.eval packed.length) := by
    have clock : countedCapacityChildClock.eval packed.length = steinerUnaryLoadAddressTime packed.length := by
      simp only [countedCapacityChildClock,steinerUnaryLoadAddressMachine_polytime,steinerUnaryLoadAddressTime,
        Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X]
    rw [clock]
    exact steinerUnaryLoadAddressMachine_run cells size row column
  have run := StackIndexEmbedding.mountedReturn_run countedCapacityChildSlots countedCapacityReadTag .finish extra
    (base := CountedCapacityRead.m) (host := countedCapacityProgram) (fun _ => rfl) child
  rw [first,last] at run
  have single (word : List CountedCapacitySymbol) :
      Function.update extra (countedCapacityChildSlots (0 : Fin 9)) word = countedCapacityTapes word [] [] [] := by
    funext slot
    fin_cases slot <;> rfl
  rw [single,single] at run
  exact run

private def countedCapacityFinish (word : List CountedCapacitySymbol) :
    CountedCapacityRun (countedCapacityCfg (some .finish) (countedCapacityTapes word [] [] []))
      (haltList steinerUnaryCountedCapacityReadMachine word) 1 := by
  apply countedCapacityOne
  change some (countedCapacityCfg none (countedCapacityTapes word [] [] [])) = _
  apply congrArg some
  apply congrArg (TM2.Cfg.mk none countedCapacityInitial)
  funext slot
  fin_cases slot <;> rfl

private theorem countedCapacityRawLength (cells : List (List Bool)) (size row column : ℕ) :
    (encodeSteinerUnaryCountedCapacityRead cells size row column).length =
      row+column+size+3+(encodeSteinerUnaryBitCells cells).length := by
  simp only [encodeSteinerUnaryCountedCapacityRead,encodeSteinerUnaryCountedCapacityCells,List.length_append,
    List.length_cons,List.length_replicate]
  omega

private theorem countedCapacityPackedLength (cells : List (List Bool)) (size row column : ℕ) :
    (encodeSteinerUnaryLoadAddress cells size row column).length =
      (encodeSteinerUnaryCountedCapacityRead cells size row column).length+1 := by
  rw [countedCapacityPacked_parts,countedCapacityRawLength]
  simp only [List.length_append,List.length_cons,List.length_replicate]
  omega

/-- The supplied lookup clock increases by one input symbol and linear framing work. -/
noncomputable def steinerUnaryCountedCapacityReadClock : Polynomial ℕ :=
  countedCapacityChildClock.comp (Polynomial.X+Polynomial.C 1)+Polynomial.C 2*Polynomial.X+Polynomial.C 2

/-- An extracted cell fits within the counted table, including its present marker. -/
theorem steinerUnaryCountedCapacityReadAnswer_length_le (cells : List (List Bool)) (size row column : ℕ) :
    (steinerUnaryCountedCapacityReadAnswer cells size row column).length ≤
      (encodeSteinerUnaryCountedCapacityRead cells size row column).length := by
  apply (steinerUnaryBitWordLookupAnswer_length_le cells (column+size*row)).trans
  rw [countedCapacityRawLength]
  omega

/-- Read the indexed capacity natively from the two ranks and a counted table. -/
noncomputable def steinerUnaryCountedCapacityReadMachine_run (cells : List (List Bool)) (size row column : ℕ) :
    let raw := encodeSteinerUnaryCountedCapacityRead cells size row column
    TM2OutputsInTime steinerUnaryCountedCapacityReadMachine raw (some (steinerUnaryCountedCapacityReadAnswer cells size row column))
      (steinerUnaryCountedCapacityReadClock.eval raw.length) := by
  let raw := encodeSteinerUnaryCountedCapacityRead cells size row column
  let out := steinerUnaryCountedCapacityReadAnswer cells size row column
  let packed := encodeSteinerUnaryLoadAddress cells size row column
  have run := countedCapacityThen
    (countedCapacityThen (countedCapacityThen (countedCapacitySplit cells size row column)
      (countedCapacityPrepare cells size row column)) (countedCapacityReadRun cells size row column))
    (countedCapacityFinish out)
  have initial : initList steinerUnaryCountedCapacityReadMachine raw =
      countedCapacityCfg (some (.move .readRow)) (countedCapacityTapes raw [] [] []) := by
    apply congrArg (TM2.Cfg.mk (some (CountedCapacityLabel.move .readRow)) countedCapacityInitial)
    funext slot
    fin_cases slot <;> rfl
  change EvalsToInTime _ (initList steinerUnaryCountedCapacityReadMachine raw) (some (haltList _ out)) _
  rw [initial]
  refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
  change row+column+size+3+(row+column+size+4)+countedCapacityChildClock.eval packed.length+1 ≤
    steinerUnaryCountedCapacityReadClock.eval raw.length
  have length : packed.length = raw.length+1 := countedCapacityPackedLength cells size row column
  have count : raw.length = row+column+size+3+(encodeSteinerUnaryBitCells cells).length :=
    countedCapacityRawLength cells size row column
  rw [length]
  simp only [steinerUnaryCountedCapacityReadClock,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_comp,
    Polynomial.eval_X,Polynomial.eval_C]
  omega

noncomputable def steinerUnaryCountedCapacityReadMachine_polytime :
    TM2ComputableInPolyTime
      (fun input : List (List Bool) × ℕ × ℕ × ℕ => encodeSteinerUnaryCountedCapacityRead input.1 input.2.1 input.2.2.1 input.2.2.2)
      id (fun input => steinerUnaryCountedCapacityReadAnswer input.1 input.2.1 input.2.2.1 input.2.2.2) where
  tm := steinerUnaryCountedCapacityReadMachine
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time := steinerUnaryCountedCapacityReadClock
  outputsFun input := by
    simpa only [Equiv.refl,id_eq,List.map_id_fun] using
      steinerUnaryCountedCapacityReadMachine_run input.1 input.2.1 input.2.2.1 input.2.2.2

end OnlineReachabilityPreservers
