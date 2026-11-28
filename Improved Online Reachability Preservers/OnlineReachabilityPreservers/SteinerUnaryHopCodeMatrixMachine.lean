import OnlineReachabilityPreservers.SteinerDistanceHopTransferRows

/-! Add the diagonal and row boundaries to an ordered adjacency bit stream. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

private abbrev HopCodesSymbol := SteinerUnaryCappedRowsSymbol
private abbrev HopCodesRegister := Option HopCodesSymbol

private inductive HopCodesLabel where
  | first | dimensions | row | cell (carry : Bool) | restore | clear | finish
  deriving Fintype

private abbrev HopCodesProgram := StackMachineTag.Program (Fin 4) HopCodesSymbol HopCodesLabel HopCodesRegister

private def hopCodesTally : HopCodesSymbol := Sum.inr (some true)
private def hopCodesBound : HopCodesSymbol := Sum.inl false
private def hopCodesRowMark : HopCodesSymbol := Sum.inl true
private def hopCodesFieldMark : HopCodesSymbol := Sum.inr none
private def hopCodesFlag (bit : Bool) : HopCodesSymbol := Sum.inr (some bit)

private def hopCodesNext (label : HopCodesLabel) : HopCodesProgram := load (fun _ => none) (goto fun _ => label)
private def hopCodesPop (slot : Fin 4) (code : HopCodesProgram) : HopCodesProgram := pop slot (fun _ seen => seen) code
private def hopCodesPeek (slot : Fin 4) (code : HopCodesProgram) : HopCodesProgram := peek slot (fun _ seen => seen) code
private def hopCodesSeen (r : HopCodesRegister) : HopCodesSymbol := r.getD hopCodesBound

private def hopCodesCode (diagonal flag : Bool) : ℕ := if diagonal then 0 else if flag then 1 else 2

private def hopCodesEmit (diagonal flag : Bool) : HopCodesProgram :=
  let endField := push 3 (fun _ => hopCodesFieldMark) (hopCodesNext (.cell diagonal))
  match diagonal,flag with
  | true,_ => endField
  | false,true => push 3 (fun _ => hopCodesTally) endField
  | false,false => push 3 (fun _ => hopCodesTally) (push 3 (fun _ => hopCodesTally) endField)

private def hopCodesProgram : HopCodesLabel → HopCodesProgram
  | .first => hopCodesPop 0 <| branch (· == some hopCodesTally)
      (push 3 (fun _ => hopCodesTally) (hopCodesNext .dimensions))
      (push 3 (fun _ => hopCodesBound) (hopCodesNext .row))
  | .dimensions => hopCodesPop 0 <| branch (· == some hopCodesTally)
      (push 1 (fun _ => Sum.inl false) <| push 3 (fun _ => hopCodesTally) (hopCodesNext .dimensions))
      (push 1 (fun _ => Sum.inl true) <| push 3 (fun _ => hopCodesBound) (hopCodesNext .row))
  | .row => hopCodesPeek 0 <| branch Option.isSome (hopCodesNext (.cell false)) (hopCodesNext .clear)
  | .cell carry => hopCodesPop 1 <| branch Option.isSome
      (push 2 (fun _ => Sum.inl carry) <| branch (· == some (Sum.inl true))
        (hopCodesPop 0 (hopCodesEmit true false))
        (hopCodesPop 0 <| branch (· == some (hopCodesFlag true)) (hopCodesEmit false true) (hopCodesEmit false false)))
      (push 3 (fun _ => hopCodesRowMark) (hopCodesNext .restore))
  | .restore => hopCodesPop 2 <| branch Option.isSome
      (push 1 hopCodesSeen (hopCodesNext .restore)) (hopCodesNext .row)
  | .clear => hopCodesPop 1 <| branch Option.isSome (hopCodesNext .clear) (hopCodesNext .finish)
  | .finish => hopCodesPop 3 <| branch Option.isSome
      (push 0 hopCodesSeen (hopCodesNext .finish)) (load (fun _ => none) halt)

/-- Keep a row-length mask marking the diagonal. Shift it one place
after each row and write a delimiter after every code and row. -/
abbrev steinerUnaryHopCodeMatrixMachine : FinTM2 where
  K := Fin 4
  k₀ := 0
  k₁ := 0
  Γ _ := HopCodesSymbol
  Λ := HopCodesLabel
  main := .first
  σ := HopCodesRegister
  initialState := none
  m := hopCodesProgram

private def hopCodesTapes (i m w o : List HopCodesSymbol) : Fin 4 → List HopCodesSymbol := ![i,m,w,o]

private def hopCodesCfg (label : Option HopCodesLabel) (i m w o : List HopCodesSymbol) :
    steinerUnaryHopCodeMatrixMachine.Cfg := ⟨label,none,hopCodesTapes i m w o⟩

private theorem hopCodesUpdate0 (i m w o v : List HopCodesSymbol) :
    Function.update (hopCodesTapes i m w o) 0 v = hopCodesTapes v m w o := by
  funext s
  fin_cases s <;> simp [hopCodesTapes,Function.update]

private theorem hopCodesUpdate1 (i m w o v : List HopCodesSymbol) :
    Function.update (hopCodesTapes i m w o) 1 v = hopCodesTapes i v w o := by
  funext s
  fin_cases s <;> simp [hopCodesTapes,Function.update]

private theorem hopCodesUpdate2 (i m w o v : List HopCodesSymbol) :
    Function.update (hopCodesTapes i m w o) 2 v = hopCodesTapes i m v o := by
  funext s
  fin_cases s <;> simp [hopCodesTapes,Function.update]

private theorem hopCodesUpdate3 (i m w o v : List HopCodesSymbol) :
    Function.update (hopCodesTapes i m w o) 3 v = hopCodesTapes i m w v := by
  funext s
  fin_cases s <;> simp [hopCodesTapes,Function.update]

private abbrev HopCodesRun (a b : steinerUnaryHopCodeMatrixMachine.Cfg) (time : ℕ) :=
  EvalsToInTime steinerUnaryHopCodeMatrixMachine.step a (some b) time

private def hopCodesOne {a b : steinerUnaryHopCodeMatrixMachine.Cfg}
    (move : steinerUnaryHopCodeMatrixMachine.step a = some b) : HopCodesRun a b 1 := ⟨⟨1,move⟩,le_rfl⟩

private def hopCodesThen {a b c : steinerUnaryHopCodeMatrixMachine.Cfg} {x y : ℕ}
    (first : HopCodesRun a b x) (second : HopCodesRun b c y) : HopCodesRun a c (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ first second

private def hopCodesRelax {a b : steinerUnaryHopCodeMatrixMachine.Cfg} {x y : ℕ}
    (run : HopCodesRun a b x) (bound : x ≤ y) : HopCodesRun a b y := ⟨run.toEvalsTo,run.steps_le_m.trans bound⟩

private theorem hopCodesFirst_tally (i : List HopCodesSymbol) :
    steinerUnaryHopCodeMatrixMachine.step (hopCodesCfg (some .first) (hopCodesTally::i) [] [] []) =
      some (hopCodesCfg (some .dimensions) i [] [] [hopCodesTally]) := by
  simp only [FinTM2.step,steinerUnaryHopCodeMatrixMachine,hopCodesCfg,Turing.TM2.step,Turing.TM2.stepAux,
    hopCodesProgram,hopCodesPop,hopCodesNext,hopCodesUpdate0,hopCodesUpdate3]
  rfl

private theorem hopCodesFirst_zero (i : List HopCodesSymbol) :
    steinerUnaryHopCodeMatrixMachine.step (hopCodesCfg (some .first) (hopCodesBound::i) [] [] []) =
      some (hopCodesCfg (some .row) i [] [] [hopCodesBound]) := by
  simp only [FinTM2.step,steinerUnaryHopCodeMatrixMachine,hopCodesCfg,Turing.TM2.step,Turing.TM2.stepAux,
    hopCodesProgram,hopCodesPop,hopCodesNext,hopCodesUpdate0,hopCodesUpdate3]
  rfl

private theorem hopCodesDim_push (i m o : List HopCodesSymbol) :
    steinerUnaryHopCodeMatrixMachine.step (hopCodesCfg (some .dimensions) (hopCodesTally::i) m [] o) =
      some (hopCodesCfg (some .dimensions) i (Sum.inl false::m) [] (hopCodesTally::o)) := by
  simp only [FinTM2.step,steinerUnaryHopCodeMatrixMachine,hopCodesCfg,Turing.TM2.step,Turing.TM2.stepAux,
    hopCodesProgram,hopCodesPop,hopCodesNext,hopCodesUpdate0,hopCodesUpdate1,hopCodesUpdate3]
  rfl

private theorem hopCodesDim_end (i m o : List HopCodesSymbol) :
    steinerUnaryHopCodeMatrixMachine.step (hopCodesCfg (some .dimensions) (hopCodesBound::i) m [] o) =
      some (hopCodesCfg (some .row) i (Sum.inl true::m) [] (hopCodesBound::o)) := by
  simp only [FinTM2.step,steinerUnaryHopCodeMatrixMachine,hopCodesCfg,Turing.TM2.step,Turing.TM2.stepAux,
    hopCodesProgram,hopCodesPop,hopCodesNext,hopCodesUpdate0,hopCodesUpdate1,hopCodesUpdate3]
  rfl

private def hopCodesDimensions (n : ℕ) (i m o : List HopCodesSymbol) :
    HopCodesRun (hopCodesCfg (some .dimensions) (List.replicate n hopCodesTally++hopCodesBound::i) m [] o)
      (hopCodesCfg (some .row) i (Sum.inl true::(List.replicate n (Sum.inl false)++m)) []
        (hopCodesBound::(List.replicate n hopCodesTally++o))) (n+1) := by
  induction n generalizing m o with
  | zero => exact hopCodesOne (hopCodesDim_end i m o)
  | succ n ih =>
    have run := hopCodesThen (hopCodesOne (hopCodesDim_push _ m o)) (ih (Sum.inl false::m) (hopCodesTally::o))
    have replicated (symbol : HopCodesSymbol) (rest : List HopCodesSymbol) :
        List.replicate n symbol++symbol::rest = List.replicate (n+1) symbol++rest := by
      rw [List.replicate_succ',List.append_assoc,List.singleton_append]
    rw [replicated,replicated] at run
    exact hopCodesRelax run (by omega)

private def hopCodesDiagonal (n source : ℕ) : List Bool :=
  List.ofFn fun next : Fin n => decide (next.val = source)

private theorem hopCodesDiagonal_zero (n : ℕ) :
    hopCodesDiagonal (n+1) 0 = true::List.replicate n false := by
  apply List.ext_getElem
  · simp [hopCodesDiagonal]
  · intro index hleft hright
    cases index with
    | zero => simp [hopCodesDiagonal]
    | succ index => simp [hopCodesDiagonal,List.getElem_replicate]

private def hopCodesShift (carry : Bool) (mask : List Bool) : List Bool :=
  (carry::mask).take mask.length

private theorem hopCodesDiagonal_next (n source : ℕ) :
    hopCodesShift false (hopCodesDiagonal n source) = hopCodesDiagonal n (source+1) := by
  apply List.ext_getElem
  · simp [hopCodesShift,hopCodesDiagonal]
  · intro index hleft hright
    cases index with
    | zero => simp [hopCodesShift,hopCodesDiagonal]
    | succ index => simp [hopCodesShift,hopCodesDiagonal,List.getElem_take]

private def hopCodesStart (n : ℕ) (i : List HopCodesSymbol) :
    HopCodesRun (hopCodesCfg (some .first) (encodeSteinerUnaryRoundCap n++i) [] [] [])
      (hopCodesCfg (some .row) i ((hopCodesDiagonal n 0).map Sum.inl) [] (encodeSteinerUnaryRoundCap n).reverse)
      (n+1) := by
  cases n with
  | zero => exact hopCodesOne (hopCodesFirst_zero i)
  | succ n =>
    have loaded := hopCodesThen (hopCodesOne (hopCodesFirst_tally _)) (hopCodesDimensions n i [] [hopCodesTally])
    rw [hopCodesDiagonal_zero]
    have front : encodeSteinerUnaryRoundCap (n+1)++i = hopCodesTally::(List.replicate n hopCodesTally++hopCodesBound::i) := by
      simp only [encodeSteinerUnaryRoundCap,hopCodesTally,hopCodesBound,List.replicate_succ,List.cons_append,
        List.append_assoc,List.nil_append]
    rw [front]
    rw [show List.replicate n hopCodesTally++[hopCodesTally] = List.replicate (n+1) hopCodesTally from
      (List.replicate_succ' ..).symm] at loaded
    simp only [encodeSteinerUnaryRoundCap,hopCodesTally,hopCodesBound,List.map_cons,List.map_replicate,List.reverse_append,
      List.reverse_replicate,List.reverse_cons,List.reverse_nil,List.nil_append,List.cons_append,List.append_nil] at loaded ⊢
    exact hopCodesRelax loaded (by omega)

private theorem hopCodesRow_start (symbol : HopCodesSymbol) (i m o : List HopCodesSymbol) :
    steinerUnaryHopCodeMatrixMachine.step (hopCodesCfg (some .row) (symbol::i) m [] o) =
      some (hopCodesCfg (some (.cell false)) (symbol::i) m [] o) := by
  simp only [FinTM2.step,steinerUnaryHopCodeMatrixMachine,hopCodesCfg,Turing.TM2.step,Turing.TM2.stepAux,
    hopCodesProgram,hopCodesPeek,hopCodesNext]
  rfl

private theorem hopCodesRow_eof (m o : List HopCodesSymbol) :
    steinerUnaryHopCodeMatrixMachine.step (hopCodesCfg (some .row) [] m [] o) =
      some (hopCodesCfg (some .clear) [] m [] o) := by
  simp only [FinTM2.step,steinerUnaryHopCodeMatrixMachine,hopCodesCfg,Turing.TM2.step,Turing.TM2.stepAux,
    hopCodesProgram,hopCodesPeek,hopCodesNext]
  rfl

private def hopCodesField (diagonal flag : Bool) : List HopCodesSymbol :=
  encodeSteinerUnaryRoundPriorVector [hopCodesCode diagonal flag]

private theorem hopCodesCell_step (carry diagonal flag : Bool) (i m w o : List HopCodesSymbol) :
    steinerUnaryHopCodeMatrixMachine.step (hopCodesCfg (some (.cell carry)) (hopCodesFlag flag::i) (Sum.inl diagonal::m) w o) =
      some (hopCodesCfg (some (.cell diagonal)) i m (Sum.inl carry::w) ((hopCodesField diagonal flag).reverse++o)) := by
  cases diagonal <;> cases flag <;>
    simp only [FinTM2.step,steinerUnaryHopCodeMatrixMachine,hopCodesCfg,Turing.TM2.step,Turing.TM2.stepAux,
      hopCodesProgram,hopCodesPop,hopCodesEmit,hopCodesNext,hopCodesUpdate0,hopCodesUpdate1,hopCodesUpdate2,hopCodesUpdate3]
  all_goals rfl

private theorem hopCodesCell_end (i w o : List HopCodesSymbol) (carry : Bool) :
    steinerUnaryHopCodeMatrixMachine.step (hopCodesCfg (some (.cell carry)) i [] w o) =
      some (hopCodesCfg (some .restore) i [] w (hopCodesRowMark::o)) := by
  simp only [FinTM2.step,steinerUnaryHopCodeMatrixMachine,hopCodesCfg,Turing.TM2.step,Turing.TM2.stepAux,
    hopCodesProgram,hopCodesPop,hopCodesNext,hopCodesUpdate1,hopCodesUpdate3]
  rfl

private def hopCodesFields (mask flags : List Bool) : List HopCodesSymbol :=
  (mask.zip flags).flatMap fun (diagonal,flag) => hopCodesField diagonal flag

private theorem hopCodesShift_cons (carry diagonal : Bool) (mask : List Bool) :
    hopCodesShift carry (diagonal::mask) = carry::hopCodesShift diagonal mask := rfl

private def hopCodesReadRow (carry : Bool) (mask flags : List Bool) (sized : mask.length = flags.length)
    (i w o : List HopCodesSymbol) :
    HopCodesRun (hopCodesCfg (some (.cell carry)) (flags.map hopCodesFlag++i) (mask.map Sum.inl) w o)
      (hopCodesCfg (some .restore) i [] (((hopCodesShift carry mask).map Sum.inl).reverse++w)
        ((hopCodesFields mask flags++[hopCodesRowMark]).reverse++o)) (mask.length+1) := by
  induction mask generalizing carry flags w o with
  | nil =>
    cases flags with
    | nil => exact hopCodesOne (hopCodesCell_end i w o carry)
    | cons head tail => simp at sized
  | cons diagonal mask ih =>
    cases flags with
    | nil => simp at sized
    | cons flag flags =>
      simp only [List.length_cons,Nat.succ.injEq] at sized
      have first := hopCodesOne (hopCodesCell_step carry diagonal flag (flags.map hopCodesFlag++i) (mask.map Sum.inl) w o)
      have rest := ih diagonal flags sized (Sum.inl carry::w) ((hopCodesField diagonal flag).reverse++o)
      have run := hopCodesThen first rest
      simpa only [List.map_cons,List.cons_append,hopCodesShift_cons,List.reverse_cons,List.zip_cons_cons,hopCodesFields,
        List.flatMap_cons,List.reverse_append,List.append_assoc,List.singleton_append,List.nil_append,List.length_cons,
        Nat.add_assoc,Nat.add_left_comm] using run

private theorem hopCodesRestore_push (symbol : HopCodesSymbol) (i m w o : List HopCodesSymbol) :
    steinerUnaryHopCodeMatrixMachine.step (hopCodesCfg (some .restore) i m (symbol::w) o) =
      some (hopCodesCfg (some .restore) i (symbol::m) w o) := by
  simp only [FinTM2.step,steinerUnaryHopCodeMatrixMachine,hopCodesCfg,Turing.TM2.step,Turing.TM2.stepAux,
    hopCodesProgram,hopCodesPop,hopCodesNext,hopCodesSeen,hopCodesUpdate1,hopCodesUpdate2]
  rfl

private theorem hopCodesRestore_end (i m o : List HopCodesSymbol) :
    steinerUnaryHopCodeMatrixMachine.step (hopCodesCfg (some .restore) i m [] o) =
      some (hopCodesCfg (some .row) i m [] o) := by
  simp only [FinTM2.step,steinerUnaryHopCodeMatrixMachine,hopCodesCfg,Turing.TM2.step,Turing.TM2.stepAux,
    hopCodesProgram,hopCodesPop,hopCodesNext,hopCodesUpdate2]
  rfl

private def hopCodesRestore (i m w o : List HopCodesSymbol) :
    HopCodesRun (hopCodesCfg (some .restore) i m w o)
      (hopCodesCfg (some .row) i (w.reverse++m) [] o) (w.length+1) := by
  induction w generalizing m with
  | nil => exact hopCodesOne (hopCodesRestore_end i m o)
  | cons symbol w ih =>
    have run := hopCodesThen (hopCodesOne (hopCodesRestore_push symbol i m w o)) (ih (symbol::m))
    simpa only [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,Nat.add_left_comm] using run

private def hopCodesOneRow (n source : ℕ) (flags : List Bool) (size : flags.length = n) (nonzero : 0 < n) (i o : List HopCodesSymbol) :
    let mask := hopCodesDiagonal n source
    HopCodesRun (hopCodesCfg (some .row) (flags.map hopCodesFlag++i) (mask.map Sum.inl) [] o)
      (hopCodesCfg (some .row) i ((hopCodesDiagonal n (source+1)).map Sum.inl) []
        ((hopCodesFields mask flags++[hopCodesRowMark]).reverse++o)) (2*n+3) := by
  let mask := hopCodesDiagonal n source
  have matching : mask.length = flags.length := by simp [mask,hopCodesDiagonal,size]
  have start : HopCodesRun (hopCodesCfg (some .row) (flags.map hopCodesFlag++i) (mask.map Sum.inl) [] o)
      (hopCodesCfg (some (.cell false)) (flags.map hopCodesFlag++i) (mask.map Sum.inl) [] o) 1 := by
    cases flags with
    | nil => simp at size; omega
    | cons flag tail => exact hopCodesOne (hopCodesRow_start _ _ _ _)
  have read := hopCodesReadRow false mask flags matching i [] o
  rw [List.append_nil,hopCodesDiagonal_next] at read
  have restore := hopCodesRestore i [] ((hopCodesDiagonal n (source+1)).map Sum.inl).reverse
    ((hopCodesFields mask flags++[hopCodesRowMark]).reverse++o)
  rw [List.reverse_reverse,List.append_nil,List.length_reverse,List.length_map] at restore
  refine hopCodesRelax (hopCodesThen (hopCodesThen start read) restore) ?_
  simp [mask,hopCodesDiagonal]
  omega

private def hopCodesFlags (rows : List (List Bool)) : List HopCodesSymbol := rows.flatMap (List.map hopCodesFlag)

private def hopCodesEncodedRows (n : ℕ) : ℕ → List (List Bool) → List HopCodesSymbol
  | _, [] => []
  | source, flags::rows =>
    (hopCodesFields (hopCodesDiagonal n source) flags++[hopCodesRowMark])++hopCodesEncodedRows n (source+1) rows

private def hopCodesAllRows (n source : ℕ) (rows : List (List Bool))
    (sizes : ∀ row ∈ rows, row.length = n) (nonempty : rows ≠ [] → 0 < n) (o : List HopCodesSymbol) :
    HopCodesRun (hopCodesCfg (some .row) (hopCodesFlags rows) ((hopCodesDiagonal n source).map Sum.inl) [] o)
      (hopCodesCfg (some .clear) [] ((hopCodesDiagonal n (source+rows.length)).map Sum.inl) []
        ((hopCodesEncodedRows n source rows).reverse++o)) ((2*n+3)*rows.length+1) := by
  induction rows generalizing source o with
  | nil => simpa only [hopCodesFlags,hopCodesEncodedRows,List.flatMap_nil,List.reverse_nil,List.nil_append,
      List.length_nil,Nat.add_zero,Nat.mul_zero,Nat.zero_add] using
      hopCodesOne (hopCodesRow_eof ((hopCodesDiagonal n source).map Sum.inl) o)
  | cons flags rows ih =>
    let word := hopCodesFields (hopCodesDiagonal n source) flags++[hopCodesRowMark]
    have first := hopCodesOneRow n source flags (sizes _ (List.mem_cons_self ..)) (nonempty (by simp)) (hopCodesFlags rows) o
    have rest := ih (source+1) (fun row mem => sizes row (List.mem_cons_of_mem _ mem))
      (fun _ => nonempty (by simp)) (word.reverse++o)
    have run := hopCodesThen first rest
    have index : source+1+rows.length = source+(flags::rows).length := by simp; omega
    rw [index] at run
    change HopCodesRun (hopCodesCfg (some .row) (flags.map hopCodesFlag++hopCodesFlags rows) _ [] o)
      (hopCodesCfg (some .clear) [] _ [] ((word++hopCodesEncodedRows n (source+1) rows).reverse++o)) _
    rw [List.reverse_append,List.append_assoc]
    refine hopCodesRelax run ?_
    simp only [List.length_cons,Nat.mul_add,Nat.mul_one]
    omega

private theorem hopCodesClear_push (symbol : HopCodesSymbol) (m o : List HopCodesSymbol) :
    steinerUnaryHopCodeMatrixMachine.step (hopCodesCfg (some .clear) [] (symbol::m) [] o) =
      some (hopCodesCfg (some .clear) [] m [] o) := by
  simp only [FinTM2.step,steinerUnaryHopCodeMatrixMachine,hopCodesCfg,Turing.TM2.step,Turing.TM2.stepAux,
    hopCodesProgram,hopCodesPop,hopCodesNext,hopCodesUpdate1]
  rfl

private theorem hopCodesClear_end (o : List HopCodesSymbol) :
    steinerUnaryHopCodeMatrixMachine.step (hopCodesCfg (some .clear) [] [] [] o) =
      some (hopCodesCfg (some .finish) [] [] [] o) := by
  simp only [FinTM2.step,steinerUnaryHopCodeMatrixMachine,hopCodesCfg,Turing.TM2.step,Turing.TM2.stepAux,
    hopCodesProgram,hopCodesPop,hopCodesNext,hopCodesUpdate1]
  rfl

private def hopCodesClear (m o : List HopCodesSymbol) :
    HopCodesRun (hopCodesCfg (some .clear) [] m [] o) (hopCodesCfg (some .finish) [] [] [] o) (m.length+1) := by
  induction m with
  | nil => exact hopCodesOne (hopCodesClear_end o)
  | cons symbol m ih =>
    refine hopCodesRelax (hopCodesThen (hopCodesOne (hopCodesClear_push symbol m o)) ih) ?_
    simp only [List.length_cons,Nat.add_assoc]
    omega

private theorem hopCodesFinish_push (symbol : HopCodesSymbol) (i o : List HopCodesSymbol) :
    steinerUnaryHopCodeMatrixMachine.step (hopCodesCfg (some .finish) i [] [] (symbol::o)) =
      some (hopCodesCfg (some .finish) (symbol::i) [] [] o) := by
  simp only [FinTM2.step,steinerUnaryHopCodeMatrixMachine,hopCodesCfg,Turing.TM2.step,Turing.TM2.stepAux,
    hopCodesProgram,hopCodesPop,hopCodesNext,hopCodesSeen,hopCodesUpdate0,hopCodesUpdate3]
  rfl

private theorem hopCodesFinish_end (i : List HopCodesSymbol) :
    steinerUnaryHopCodeMatrixMachine.step (hopCodesCfg (some .finish) i [] [] []) =
      some (hopCodesCfg none i [] [] []) := by
  simp only [FinTM2.step,steinerUnaryHopCodeMatrixMachine,hopCodesCfg,Turing.TM2.step,Turing.TM2.stepAux,
    hopCodesProgram,hopCodesPop,hopCodesUpdate3]
  rfl

private def hopCodesFinish (i o : List HopCodesSymbol) :
    HopCodesRun (hopCodesCfg (some .finish) i [] [] o) (hopCodesCfg none (o.reverse++i) [] [] []) (o.length+1) := by
  induction o generalizing i with
  | nil => exact hopCodesOne (hopCodesFinish_end i)
  | cons symbol o ih =>
    have run := hopCodesThen (hopCodesOne (hopCodesFinish_push symbol i o)) (ih (symbol::i))
    simpa only [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,Nat.add_left_comm] using run

private def hopCodesFlagRows {n : ℕ} (flags : Fin n × Fin n → Bool) : List (List Bool) :=
  List.ofFn fun source => List.ofFn fun next => flags (source,next)

/-- The unary vertex count and the ordered, unframed adjacency bits. -/
def encodeSteinerUnaryHopFlagMatrix {n : ℕ} (flags : Fin n × Fin n → Bool) : List SteinerUnaryCappedRowsSymbol :=
  encodeSteinerUnaryRoundCap n++hopCodesFlags (hopCodesFlagRows flags)

/-- The unary vertex count followed by one framed code row per source. -/
def steinerUnaryHopCodeMatrixAnswer {n : ℕ} (flags : Fin n × Fin n → Bool) : List SteinerUnaryCappedRowsSymbol :=
  encodeSteinerUnaryRoundCap n++encodeSteinerUnaryRoundDistances
    (List.ofFn fun source => List.ofFn fun next => hopCodesCode (decide (source = next)) (flags (source,next)))

private theorem hopCodesField_length_le (diagonal flag : Bool) : (hopCodesField diagonal flag).length ≤ 3 := by
  rw [hopCodesField,encodeSteinerUnaryRoundPriorVector_length]
  cases diagonal <;> cases flag <;> decide

private theorem hopCodesFields_length_le (mask flags : List Bool) :
    (hopCodesFields mask flags).length ≤ 3*mask.length := by
  induction mask generalizing flags with
  | nil => exact le_rfl
  | cons diagonal mask ih =>
    cases flags with
    | nil => simp [hopCodesFields]
    | cons flag flags =>
      change (hopCodesField diagonal flag++hopCodesFields mask flags).length ≤ 3*(mask.length+1)
      rw [List.length_append]
      have first := hopCodesField_length_le diagonal flag
      have rest := ih flags
      omega

private theorem hopCodesEncodedRows_length_le (n source : ℕ) (rows : List (List Bool)) :
    (hopCodesEncodedRows n source rows).length ≤ (3*n+1)*rows.length := by
  induction rows generalizing source with
  | nil => exact le_rfl
  | cons flags rows ih =>
    change ((hopCodesFields (hopCodesDiagonal n source) flags++[hopCodesRowMark])++
      hopCodesEncodedRows n (source+1) rows).length ≤ (3*n+1)*(rows.length+1)
    simp only [List.length_append,List.length_singleton,Nat.mul_add,Nat.mul_one]
    have first := hopCodesFields_length_le (hopCodesDiagonal n source) flags
    have length : (hopCodesDiagonal n source).length = n := by simp [hopCodesDiagonal]
    rw [length] at first
    have rest := ih (source+1)
    omega

private theorem hopCodesFields_eq {n : ℕ} (source : Fin n) (flags : Fin n × Fin n → Bool) :
    hopCodesFields (hopCodesDiagonal n source.val) (List.ofFn fun next => flags (source,next)) =
      encodeSteinerUnaryRoundPriorVector
        (List.ofFn fun next => hopCodesCode (decide (source = next)) (flags (source,next))) := by
  have zip : ((hopCodesDiagonal n source.val).zip (List.ofFn fun next => flags (source,next))).map
      (fun (diagonal,flag) => hopCodesCode diagonal flag) =
        List.ofFn fun next => hopCodesCode (decide (source = next)) (flags (source,next)) := by
    apply List.ext_getElem
    · simp [hopCodesDiagonal,List.length_zip]
    · intro i left right
      simp only [List.getElem_map,List.getElem_zip,hopCodesDiagonal,List.getElem_ofFn]
      congr 1
      apply decide_eq_decide.mpr
      constructor
      · intro eq
        exact Fin.ext eq.symm
      · intro eq
        exact congrArg Fin.val eq.symm
  rw [← zip]
  simp only [hopCodesFields,hopCodesField,encodeSteinerUnaryRoundPriorVector,List.flatMap_map,List.flatMap_cons,
    List.flatMap_nil,List.append_nil]

private theorem hopCodesEncodedRows_eq {n : ℕ} (flags : Fin n × Fin n → Bool) :
    hopCodesEncodedRows n 0 (hopCodesFlagRows flags) =
      encodeSteinerUnaryRoundDistances (List.ofFn fun source =>
        List.ofFn fun next => hopCodesCode (decide (source = next)) (flags (source,next))) := by
  let bitRow (source : Fin n) := List.ofFn fun next => flags (source,next)
  let codeRow (source : Fin n) := List.ofFn fun next => hopCodesCode (decide (source = next)) (flags (source,next))
  have suffix (offset length : ℕ) (fit : offset+length ≤ n) :
      hopCodesEncodedRows n offset (List.ofFn fun j : Fin length => bitRow ⟨offset+j.val,by omega⟩) =
        encodeSteinerUnaryRoundDistances (List.ofFn fun j : Fin length => codeRow ⟨offset+j.val,by omega⟩) := by
    induction length generalizing offset with
    | zero => rfl
    | succ length ih =>
      let first : Fin n := ⟨offset,by omega⟩
      let tail (j : Fin length) : Fin n := ⟨offset+1+j.val,by omega⟩
      have split {α : Type} (row : Fin n → α) :
          (List.ofFn fun j : Fin (length+1) => row ⟨offset+j.val,by omega⟩) =
            row first::List.ofFn (fun j => row (tail j)) := by
        rw [List.ofFn_succ]
        congr 1
        apply congrArg (@List.ofFn α length)
        funext j
        apply congrArg row
        apply Fin.ext
        simp only [tail,Fin.val_succ]
        omega
      rw [split bitRow,split codeRow]
      change (hopCodesFields (hopCodesDiagonal n offset) (bitRow first)++[hopCodesRowMark])++
          hopCodesEncodedRows n (offset+1) (List.ofFn fun j => bitRow (tail j)) =
        (encodeSteinerUnaryRoundPriorVector (codeRow first)++[hopCodesRowMark])++
          encodeSteinerUnaryRoundDistances (List.ofFn fun j => codeRow (tail j))
      have head : hopCodesFields (hopCodesDiagonal n offset) (bitRow first) =
          encodeSteinerUnaryRoundPriorVector (codeRow first) := hopCodesFields_eq first flags
      rw [head]
      exact congrArg (_++·) (ih (offset+1) (by omega))
  simpa only [hopCodesFlagRows,bitRow,codeRow,Nat.zero_add] using suffix 0 n (by omega)

private theorem hopCodesInput_length {n : ℕ} (flags : Fin n × Fin n → Bool) :
    (encodeSteinerUnaryHopFlagMatrix flags).length = n+n*n+1 := by
  simp [encodeSteinerUnaryHopFlagMatrix,hopCodesFlags,hopCodesFlagRows,encodeSteinerUnaryRoundCap,
    List.length_flatMap,List.map_ofFn,List.sum_ofFn,Nat.add_assoc]

/-- The emitted code frame grows by at most three times the input length. -/
theorem steinerUnaryHopCodeMatrixAnswer_length_le {n : ℕ} (flags : Fin n × Fin n → Bool) :
    (steinerUnaryHopCodeMatrixAnswer flags).length ≤ 3*(encodeSteinerUnaryHopFlagMatrix flags).length := by
  rw [steinerUnaryHopCodeMatrixAnswer,← hopCodesEncodedRows_eq,hopCodesInput_length,List.length_append]
  have rowSize := hopCodesEncodedRows_length_le n 0 (hopCodesFlagRows flags)
  have rowCount : (hopCodesFlagRows flags).length = n := by simp [hopCodesFlagRows]
  rw [rowCount] at rowSize
  simp only [Nat.add_mul,Nat.one_mul] at rowSize
  simp only [encodeSteinerUnaryRoundCap,List.length_append,List.length_replicate,List.length_singleton]
  rw [show (3*n)*n = 3*(n*n) by ring] at rowSize
  omega

private theorem hopCodes_init (word : List HopCodesSymbol) :
    initList steinerUnaryHopCodeMatrixMachine word = hopCodesCfg (some .first) word [] [] [] := by
  apply congrArg (fun tapes : Fin 4 → List HopCodesSymbol =>
    (⟨some .first,none,tapes⟩ : steinerUnaryHopCodeMatrixMachine.Cfg))
  funext i
  fin_cases i <;> rfl

private theorem hopCodes_halt (word : List HopCodesSymbol) :
    haltList steinerUnaryHopCodeMatrixMachine word = hopCodesCfg none word [] [] [] := by
  apply congrArg (fun tapes : Fin 4 → List HopCodesSymbol =>
    (⟨none,none,tapes⟩ : steinerUnaryHopCodeMatrixMachine.Cfg))
  funext i
  fin_cases i <;> rfl

/-- Decode the bit matrix and mark its diagonal and rows in linear native time. -/
def steinerUnaryHopCodeMatrixMachine_run {n : ℕ} (flags : Fin n × Fin n → Bool) :
    let input := encodeSteinerUnaryHopFlagMatrix flags
    TM2OutputsInTime steinerUnaryHopCodeMatrixMachine input (some (steinerUnaryHopCodeMatrixAnswer flags)) (7*input.length) := by
  let rows := hopCodesFlagRows flags
  let cap := encodeSteinerUnaryRoundCap n
  let output := steinerUnaryHopCodeMatrixAnswer flags
  have dimensions := hopCodesStart n (hopCodesFlags rows)
  have sizes : ∀ row ∈ rows, row.length = n := by
    intro row present
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp present
    simp
  have positive : rows ≠ [] → 0 < n := by
    intro nonempty
    by_contra! bad
    have zero : n = 0 := by omega
    apply nonempty
    exact List.length_eq_zero_iff.mp (by simp [rows,hopCodesFlagRows,zero])
  have compute := hopCodesAllRows n 0 rows sizes positive cap.reverse
  rw [hopCodesEncodedRows_eq,← List.reverse_append] at compute
  have empty := hopCodesClear ((hopCodesDiagonal n (0+rows.length)).map Sum.inl) output.reverse
  have final := hopCodesFinish [] output.reverse
  rw [List.reverse_reverse,List.append_nil,List.length_reverse] at final
  have run := hopCodesThen (hopCodesThen (hopCodesThen dimensions compute) empty) final
  change HopCodesRun (initList steinerUnaryHopCodeMatrixMachine (encodeSteinerUnaryHopFlagMatrix flags))
    (haltList steinerUnaryHopCodeMatrixMachine output) _
  rw [hopCodes_init,hopCodes_halt]
  refine hopCodesRelax run ?_
  have outputSize := steinerUnaryHopCodeMatrixAnswer_length_le flags
  rw [hopCodesInput_length] at outputSize ⊢
  simp only [rows,hopCodesFlagRows,List.length_ofFn,List.length_map,hopCodesDiagonal]
  change output.length ≤ 3*(n+n*n+1) at outputSize
  have exactOutput : output.length ≤ 3*(n*n)+2*n+1 := by
    have enc := hopCodesEncodedRows_length_le n 0 rows
    change (cap++_).length ≤ _
    rw [← hopCodesEncodedRows_eq,List.length_append]
    simp only [cap,encodeSteinerUnaryRoundCap,List.length_append,List.length_replicate,List.length_singleton]
    simp only [rows,hopCodesFlagRows,List.length_ofFn,Nat.add_mul,Nat.one_mul] at enc
    rw [show (3*n)*n = 3*(n*n) by ring] at enc
    exact Nat.le_trans (Nat.add_le_add_left enc _) (by omega)
  simp only [Nat.add_mul,Nat.mul_assoc]
  omega

/-- The code matrix adapter has a linear transition polynomial. -/
noncomputable def steinerUnaryHopCodeMatrixMachine_polytime :
    TM2ComputableInPolyTime
      (fun request : Σ n : ℕ, (Fin n × Fin n → Bool) => encodeSteinerUnaryHopFlagMatrix request.2)
      id (fun request => steinerUnaryHopCodeMatrixAnswer request.2) where
  tm := steinerUnaryHopCodeMatrixMachine
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time := Polynomial.C 7*Polynomial.X
  outputsFun request := by
    simpa only [Equiv.refl,List.map_id_fun,id_eq,Polynomial.eval_C_mul,Polynomial.eval_X] using
      steinerUnaryHopCodeMatrixMachine_run request.2

/-- The native adapter's graph codes agree with the relaxation, including
zero on the diagonal regardless of loop membership. -/
theorem steinerUnaryHopCodeMatrixAnswer_graph {n : ℕ} (G : Arcs (Fin n)) :
    steinerUnaryHopCodeMatrixAnswer (fun edge => decide (edge ∈ G)) =
      encodeSteinerUnaryRoundCap n++encodeSteinerUnaryRoundDistances
        (List.ofFn fun source => List.ofFn fun next => steinerHopTransferCode G (source,next)) := by
  apply congrArg (fun rows => encodeSteinerUnaryRoundCap n++encodeSteinerUnaryRoundDistances rows)
  apply congrArg (@List.ofFn (List ℕ) n)
  funext source
  apply congrArg (@List.ofFn ℕ n)
  funext next
  simp [hopCodesCode,steinerHopTransferCode,Edge]
  rfl

end OnlineReachabilityPreservers
