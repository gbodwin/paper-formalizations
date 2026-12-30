import OnlineReachabilityPreservers.SteinerUnarySeedRejectionMachine
import OnlineReachabilityPreservers.SteinerStackFrame

/-! Read a finite index array using one retained population count. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

/-- The hub and thin decoder stages are successive draws from one range. -/
def consumeSteinerSeedIndices (N : ℕ) : ℕ → List Bool → Option (List (Fin N × ℕ) × List Bool)
  | 0,bits => some ([],bits)
  | count+1,bits => (consumeFairIndex N bits).bind fun (row,rest) =>
      (consumeSteinerSeedIndices N count rest).map fun (rows,tail) => (row::rows,tail)

private abbrev BatchIndexSymbol := SteinerSeedWordsSymbol
private abbrev BatchIndexChild := steinerUnarySeedRejectionMachine

private instance : Fintype BatchIndexChild.Λ := BatchIndexChild.ΛFin
private instance : Fintype BatchIndexChild.σ := BatchIndexChild.σFin

private inductive BatchIndexLabel where
  | count | population | draw | feed | restore | sample (label : BatchIndexChild.Λ)
  | collect | clearPopulation | finish | rejectCount | rejectPopulation | rejectRows
  deriving Fintype

private abbrev BatchIndexRegister := Option BatchIndexSymbol × BatchIndexChild.σ
private abbrev BatchIndexProgram := StackMachineTag.Program (Fin 9) BatchIndexSymbol BatchIndexLabel BatchIndexRegister

private def batchIndexMark : BatchIndexSymbol := Sum.inl true
private def batchIndexRowEnd : BatchIndexSymbol := Sum.inl false
private def batchIndexField : BatchIndexSymbol := Sum.inr none
private def batchIndexBit (b : Bool) : BatchIndexSymbol := Sum.inr (some b)
private def batchIndexMarks (n : ℕ) : List BatchIndexSymbol := List.replicate n batchIndexMark
private def batchIndexInitial : BatchIndexRegister := (none,BatchIndexChild.initialState)

private def batchIndexNext (label : BatchIndexLabel) : BatchIndexProgram :=
  load (fun _ => batchIndexInitial) (goto fun _ => label)
private def batchIndexStop : BatchIndexProgram := load (fun _ => batchIndexInitial) halt
private def batchIndexPop (slot : Fin 9) (rest : BatchIndexProgram) : BatchIndexProgram :=
  pop slot (fun _ x => (x,BatchIndexChild.initialState)) rest
private def batchIndexKeep (slot : Fin 9) (rest : BatchIndexProgram) : BatchIndexProgram :=
  push slot (fun r => r.1.getD batchIndexField) rest
private def batchIndexDiscard (slot : Fin 9) (again : BatchIndexLabel) (finish : BatchIndexProgram) : BatchIndexProgram :=
  batchIndexPop slot <| branch (fun r => r.1.isSome) (batchIndexNext again) finish
private def batchIndexCopy (src dest : Fin 9) (again : BatchIndexLabel) (finish : BatchIndexProgram) : BatchIndexProgram :=
  batchIndexPop src <| branch (fun r => r.1.isSome) (batchIndexKeep dest (batchIndexNext again)) finish
private def batchIndexHeader (dest : Fin 9) (again next : BatchIndexLabel) : BatchIndexProgram :=
  batchIndexPop 0 <| branch (fun r => r.1 == some batchIndexMark)
    (batchIndexKeep dest (batchIndexNext again)) (batchIndexNext next)

private def batchIndexSlots : Fin 5 ↪ Fin 9 where
  toFun i := ⟨i.val,i.isLt.trans (by decide)⟩
  inj' := fun _ _ h => Fin.ext (congrArg (Fin.val : Fin 9 → ℕ) h)

private def batchIndexTag :
    StackMachineTag BatchIndexSymbol BatchIndexSymbol BatchIndexChild.Λ BatchIndexLabel BatchIndexChild.σ BatchIndexRegister where
  writeSymbol := id
  readSymbol := some
  writeRegister r := (none,r)
  readRegister := Prod.snd
  writeLabel := .sample
  read_written_symbol _ := rfl
  read_written_register _ := rfl

private def batchIndexCode : BatchIndexLabel → StackMachineTag.Program (Fin 5) BatchIndexSymbol BatchIndexLabel BatchIndexRegister
  | .sample label => batchIndexTag.returningStatement .collect (BatchIndexChild.m label)
  | _ => halt

private def batchIndexStart : BatchIndexLabel := .sample BatchIndexChild.main

private def batchIndexProgram : BatchIndexLabel → BatchIndexProgram
  | .count => batchIndexHeader 5 .count .population
  | .population => batchIndexHeader 6 .population .draw
  | .draw => batchIndexPop 5 <| branch (fun r => r.1.isSome)
      (push 0 (fun _ => batchIndexField) (batchIndexNext .feed))
      (push 0 (fun _ => batchIndexMark) (batchIndexNext .clearPopulation))
  | .feed => batchIndexPop 6 <| branch (fun r => r.1.isSome)
      (batchIndexKeep 0 <| batchIndexKeep 8 (batchIndexNext .feed)) (batchIndexNext .restore)
  | .restore => batchIndexCopy 8 6 .restore (batchIndexNext batchIndexStart)
  | .sample label => StackIndexEmbedding.statement batchIndexSlots (batchIndexCode (.sample label))
  | .collect => batchIndexPop 0 <| branch (fun r => r.1.isSome)
      (batchIndexKeep 7 <| branch (fun r => decide (r.1 = some batchIndexRowEnd)) (batchIndexNext .draw) (batchIndexNext .collect))
      (batchIndexNext .rejectCount)
  | .clearPopulation => batchIndexDiscard 6 .clearPopulation (batchIndexNext .finish)
  | .finish => batchIndexCopy 7 0 .finish batchIndexStop
  | .rejectCount => batchIndexDiscard 5 .rejectCount (batchIndexNext .rejectPopulation)
  | .rejectPopulation => batchIndexDiscard 6 .rejectPopulation (batchIndexNext .rejectRows)
  | .rejectRows => batchIndexDiscard 7 .rejectRows batchIndexStop

/-- Draw the requested number of indices, reusing the exact population
and returning the ordered framed rows and the untouched suffix. -/
abbrev steinerSeedIndexBatchMachine : FinTM2 where
  K := Fin 9
  k₀ := 0
  k₁ := 0
  Γ _ := BatchIndexSymbol
  Λ := BatchIndexLabel
  main := .count
  σ := BatchIndexRegister
  initialState := batchIndexInitial
  m := batchIndexProgram

/-- The two unary fields supply the draw count and the population. -/
def encodeSteinerSeedIndexBatch (request : ℕ × ℕ × List Bool) : List BatchIndexSymbol :=
  batchIndexMarks request.1 ++ batchIndexField ::
    (batchIndexMarks request.2.1 ++ batchIndexField :: request.2.2.map batchIndexBit)

private def batchIndexPayload {N : ℕ} (value : Fin N × ℕ) : List BatchIndexSymbol :=
  let word := (uniformBitsEquiv (uniformProposalWidth N)).symm
    ⟨value.1.val,value.1.isLt.trans_le (uniformProposalSize_bounds (Nat.zero_lt_of_lt value.1.isLt)).1⟩
  (List.ofFn word).map batchIndexBit ++ batchIndexField :: List.replicate value.2 batchIndexField

/-- The row contains the accepted index at its exact proposal width,
then the unary rejection count and the row delimiter. -/
def encodeSteinerSeedIndexRow {N : ℕ} (value : Fin N × ℕ) : List BatchIndexSymbol :=
  batchIndexPayload value ++ [batchIndexRowEnd]

/-- Encode the exact array and suffix, or return an empty word on exhaustion. -/
def steinerSeedIndexBatchAnswer (request : ℕ × ℕ × List Bool) : List BatchIndexSymbol :=
  ((consumeSteinerSeedIndices request.2.1 request.1 request.2.2).map (fun (rows,tail) =>
    rows.flatMap encodeSteinerSeedIndexRow ++ batchIndexMark :: tail.map batchIndexBit)).getD []

private theorem batchIndexRowLength {N : ℕ} (value : Fin N × ℕ) :
    (encodeSteinerSeedIndexRow value).length = uniformProposalWidth N + value.2 + 2 := by
  simp only [encodeSteinerSeedIndexRow,batchIndexPayload,List.length_cons,List.length_append,List.length_map,
    List.length_ofFn,List.length_replicate,List.length_nil]
  omega

private theorem batchIndexRead_eq {N : ℕ} {bits tail : List Bool} {value : Fin N × ℕ}
    (read : consumeFairIndex N bits = some (value,tail)) :
    steinerSeedRejectionAnswer (N,bits) = encodeSteinerSeedIndexRow value ++ tail.map batchIndexBit := by
  rcases value with ⟨index,count⟩
  unfold steinerSeedRejectionAnswer
  dsimp only
  rw [read]
  change (List.ofFn _).map batchIndexBit ++ batchIndexField ::
      (List.replicate count batchIndexField++batchIndexRowEnd::tail.map batchIndexBit) =
    encodeSteinerSeedIndexRow (index,count) ++ tail.map batchIndexBit
  simp only [encodeSteinerSeedIndexRow,batchIndexPayload,List.append_assoc,List.cons_append,List.nil_append]

private theorem batchIndexRead_none {N : ℕ} {bits : List Bool} (read : consumeFairIndex N bits = none) :
    steinerSeedRejectionAnswer (N,bits) = [] := by
  simp only [steinerSeedRejectionAnswer,read,Option.map_none,Option.getD_none]

private def batchIndexTapes (live count population out spare : List BatchIndexSymbol) : Fin 9 → List BatchIndexSymbol :=
  ![live,[],[],[],[],count,population,out,spare]

private def batchIndexCfg (label : Option BatchIndexLabel) (live count population out spare : List BatchIndexSymbol) :
    steinerSeedIndexBatchMachine.Cfg :=
  ⟨label,batchIndexInitial,batchIndexTapes live count population out spare⟩

private abbrev BatchIndexRun (a b : steinerSeedIndexBatchMachine.Cfg) (time : ℕ) :=
  EvalsToInTime steinerSeedIndexBatchMachine.step a (some b) time

private def batchIndexOne {a b : steinerSeedIndexBatchMachine.Cfg}
    (move : steinerSeedIndexBatchMachine.step a = some b) : BatchIndexRun a b 1 :=
  ⟨⟨1,move⟩,le_rfl⟩

private def batchIndexThen {a b c : steinerSeedIndexBatchMachine.Cfg} {x y : ℕ}
    (first : BatchIndexRun a b x) (second : BatchIndexRun b c y) : BatchIndexRun a c (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ first second

private def batchIndexRelax {a b : steinerSeedIndexBatchMachine.Cfg} {x y : ℕ}
    (run : BatchIndexRun a b x) (fit : x ≤ y) : BatchIndexRun a b y := ⟨run.toEvalsTo,run.steps_le_m.trans fit⟩

private theorem batchIndexUpdate0 (live count population out spare new : List BatchIndexSymbol) :
    Function.update (batchIndexTapes live count population out spare) 0 new = batchIndexTapes new count population out spare := by
  funext i
  fin_cases i <;> simp [batchIndexTapes,Function.update]

private theorem batchIndexUpdate5 (live count population out spare new : List BatchIndexSymbol) :
    Function.update (batchIndexTapes live count population out spare) 5 new = batchIndexTapes live new population out spare := by
  funext i
  fin_cases i <;> simp [batchIndexTapes,Function.update]

private theorem batchIndexUpdate6 (live count population out spare new : List BatchIndexSymbol) :
    Function.update (batchIndexTapes live count population out spare) 6 new = batchIndexTapes live count new out spare := by
  funext i
  fin_cases i <;> simp [batchIndexTapes,Function.update]

private theorem batchIndexUpdate7 (live count population out spare new : List BatchIndexSymbol) :
    Function.update (batchIndexTapes live count population out spare) 7 new = batchIndexTapes live count population new spare := by
  funext i
  fin_cases i <;> simp [batchIndexTapes,Function.update]

private theorem batchIndexUpdate8 (live count population out spare new : List BatchIndexSymbol) :
    Function.update (batchIndexTapes live count population out spare) 8 new = batchIndexTapes live count population out new := by
  funext i
  fin_cases i <;> simp [batchIndexTapes,Function.update]

private def batchIndexLoad
    (start finish : ℕ → List BatchIndexSymbol → steinerSeedIndexBatchMachine.Cfg)
    (step : ∀ k tail, steinerSeedIndexBatchMachine.step (start k (batchIndexMark::tail)) = some (start (k+1) tail))
    (final : ∀ k tail, steinerSeedIndexBatchMachine.step (start k (batchIndexField::tail)) = some (finish k tail))
    (n k : ℕ) (tail : List BatchIndexSymbol) :
    BatchIndexRun (start k (batchIndexMarks n++batchIndexField::tail)) (finish (n+k) tail) (n+1) := by
  induction n generalizing k with
  | zero =>
    simpa only [batchIndexMarks,List.replicate_zero,List.nil_append,Nat.zero_add] using batchIndexOne (final k tail)
  | succ n ih =>
    have trace := batchIndexThen (batchIndexOne (step k (batchIndexMarks n++batchIndexField::tail))) (ih (k+1))
    simpa only [batchIndexMarks,List.replicate_succ,List.cons_append,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using trace

private def batchIndexLoadCount (count : ℕ) (tail : List BatchIndexSymbol) :
    BatchIndexRun (batchIndexCfg (some .count) (batchIndexMarks count++batchIndexField::tail) [] [] [] [])
      (batchIndexCfg (some .population) tail (batchIndexMarks count) [] [] []) (count+1) := by
  refine batchIndexLoad (fun k live => batchIndexCfg (some .count) live (batchIndexMarks k) [] [] [])
    (fun k live => batchIndexCfg (some .population) live (batchIndexMarks k) [] [] []) ?_ ?_ count 0 tail
  · intro k live
    simp only [FinTM2.step,steinerSeedIndexBatchMachine,batchIndexCfg,TM2.step,TM2.stepAux,
      batchIndexProgram,batchIndexHeader,batchIndexPop,batchIndexKeep,batchIndexNext,batchIndexUpdate0,batchIndexUpdate5]
    rfl
  · intro k live
    simp only [FinTM2.step,steinerSeedIndexBatchMachine,batchIndexCfg,TM2.step,TM2.stepAux,
      batchIndexProgram,batchIndexHeader,batchIndexPop,batchIndexKeep,batchIndexNext,batchIndexUpdate0]
    rfl

private def batchIndexLoadPopulation (count N : ℕ) (tail : List BatchIndexSymbol) :
    BatchIndexRun (batchIndexCfg (some .population) (batchIndexMarks N++batchIndexField::tail) (batchIndexMarks count) [] [] [])
      (batchIndexCfg (some .draw) tail (batchIndexMarks count) (batchIndexMarks N) [] []) (N+1) := by
  refine batchIndexLoad (fun k live => batchIndexCfg (some .population) live (batchIndexMarks count) (batchIndexMarks k) [] [])
    (fun k live => batchIndexCfg (some .draw) live (batchIndexMarks count) (batchIndexMarks k) [] []) ?_ ?_ N 0 tail
  · intro k live
    simp only [FinTM2.step,steinerSeedIndexBatchMachine,batchIndexCfg,TM2.step,TM2.stepAux,
      batchIndexProgram,batchIndexHeader,batchIndexPop,batchIndexKeep,batchIndexNext,batchIndexUpdate0,batchIndexUpdate6]
    rfl
  · intro k live
    simp only [FinTM2.step,steinerSeedIndexBatchMachine,batchIndexCfg,TM2.step,TM2.stepAux,
      batchIndexProgram,batchIndexHeader,batchIndexPop,batchIndexKeep,batchIndexNext,batchIndexUpdate0]
    rfl

private def batchIndexMove
    (start : List BatchIndexSymbol → List BatchIndexSymbol → steinerSeedIndexBatchMachine.Cfg)
    (finish : List BatchIndexSymbol → steinerSeedIndexBatchMachine.Cfg)
    (step : ∀ tag src dst, steinerSeedIndexBatchMachine.step (start (tag::src) dst) = some (start src (tag::dst)))
    (last : ∀ dst, steinerSeedIndexBatchMachine.step (start [] dst) = some (finish dst))
    (src dst : List BatchIndexSymbol) :
    BatchIndexRun (start src dst) (finish (src.reverse++dst)) (src.length+1) := by
  induction src generalizing dst with
  | nil => exact batchIndexOne (last dst)
  | cons tag src ih =>
    simpa only [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,Nat.add_comm] using
      batchIndexThen (batchIndexOne (step tag src dst)) (ih (tag::dst))

private def batchIndexErase
    (start : List BatchIndexSymbol → steinerSeedIndexBatchMachine.Cfg) (finish : steinerSeedIndexBatchMachine.Cfg)
    (step : ∀ tag src, steinerSeedIndexBatchMachine.step (start (tag::src)) = some (start src))
    (last : steinerSeedIndexBatchMachine.step (start []) = some finish) (src : List BatchIndexSymbol) :
    BatchIndexRun (start src) finish (src.length+1) := by
  induction src with
  | nil => exact batchIndexOne last
  | cons tag src ih =>
    simpa only [List.length_cons,Nat.add_comm] using batchIndexThen (batchIndexOne (step tag src)) ih

private def batchIndexFeed (N saved count : ℕ) (word out : List BatchIndexSymbol) :
    BatchIndexRun (batchIndexCfg (some .feed) word (batchIndexMarks count) (batchIndexMarks N) out (batchIndexMarks saved))
      (batchIndexCfg (some .restore) (batchIndexMarks N++word) (batchIndexMarks count) [] out (batchIndexMarks (N+saved))) (N+1) := by
  induction N generalizing word saved with
  | zero =>
    apply batchIndexOne
    simp only [FinTM2.step,steinerSeedIndexBatchMachine,batchIndexCfg,TM2.step,TM2.stepAux,
      batchIndexProgram,batchIndexPop,batchIndexKeep,batchIndexNext,batchIndexUpdate6,batchIndexMarks,List.replicate_zero,List.nil_append,Nat.zero_add]
    rfl
  | succ N ih =>
    have move : steinerSeedIndexBatchMachine.step (batchIndexCfg (some .feed) word (batchIndexMarks count)
          (batchIndexMarks (N+1)) out (batchIndexMarks saved)) =
        some (batchIndexCfg (some .feed) (batchIndexMark::word) (batchIndexMarks count)
          (batchIndexMarks N) out (batchIndexMarks (saved+1))) := by
      simp only [FinTM2.step,steinerSeedIndexBatchMachine,batchIndexCfg,TM2.step,TM2.stepAux,
        batchIndexProgram,batchIndexPop,batchIndexKeep,batchIndexNext,batchIndexUpdate6,batchIndexUpdate0,batchIndexUpdate8]
      rfl
    simpa only [batchIndexMarks,List.replicate_succ',List.append_assoc,List.singleton_append,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using
      batchIndexThen (batchIndexOne move) (ih (saved+1) (batchIndexMark::word))

private def batchIndexRestore (word count out spare population : List BatchIndexSymbol) :
    BatchIndexRun (batchIndexCfg (some .restore) word count population out spare)
      (batchIndexCfg (some batchIndexStart) word count (spare.reverse++population) out []) (spare.length+1) := by
  refine batchIndexMove (fun src dst => batchIndexCfg (some .restore) word count dst out src)
    (fun dst => batchIndexCfg (some batchIndexStart) word count dst out []) ?_ ?_ spare population
  · intro tag src dst
    simp only [FinTM2.step,steinerSeedIndexBatchMachine,batchIndexCfg,TM2.step,TM2.stepAux,
      batchIndexProgram,batchIndexCopy,batchIndexPop,batchIndexKeep,batchIndexNext,batchIndexUpdate8,batchIndexUpdate6]
    rfl
  · intro dst
    simp only [FinTM2.step,steinerSeedIndexBatchMachine,batchIndexCfg,TM2.step,TM2.stepAux,
      batchIndexProgram,batchIndexCopy,batchIndexPop,batchIndexKeep,batchIndexNext,batchIndexUpdate8]
    rfl

private def batchIndexDrawStart (count N : ℕ) (bits out : List BatchIndexSymbol) :
    BatchIndexRun (batchIndexCfg (some .draw) bits (batchIndexMarks (count+1)) (batchIndexMarks N) out [])
      (batchIndexCfg (some batchIndexStart) (batchIndexMarks N++batchIndexField::bits) (batchIndexMarks count) (batchIndexMarks N) out [])
      (2*N+3) := by
  have take : steinerSeedIndexBatchMachine.step (batchIndexCfg (some .draw) bits (batchIndexMarks (count+1)) (batchIndexMarks N) out []) =
      some (batchIndexCfg (some .feed) (batchIndexField::bits) (batchIndexMarks count) (batchIndexMarks N) out []) := by
    simp only [FinTM2.step,steinerSeedIndexBatchMachine,batchIndexCfg,TM2.step,TM2.stepAux,
      batchIndexProgram,batchIndexPop,batchIndexNext,batchIndexUpdate5,batchIndexUpdate0]
    rfl
  have feed := batchIndexFeed N 0 count (batchIndexField::bits) out
  rw [Nat.add_zero] at feed
  have restore := batchIndexRestore (batchIndexMarks N++batchIndexField::bits) (batchIndexMarks count) out (batchIndexMarks N) []
  simp only [batchIndexMarks,List.reverse_replicate,List.append_nil,List.length_replicate] at restore
  exact batchIndexRelax (batchIndexThen (batchIndexThen (batchIndexOne take) feed) restore) (by omega)

private noncomputable def batchIndexMounted (count pop out : List BatchIndexSymbol) (c : BatchIndexChild.Cfg) :
    steinerSeedIndexBatchMachine.Cfg :=
  StackIndexEmbedding.configuration batchIndexSlots (batchIndexTapes [] count pop out [])
    (batchIndexTag.returningConfiguration .collect c)

private theorem batchIndexMountStep (count pop out : List BatchIndexSymbol) {a b : BatchIndexChild.Cfg}
    (step : BatchIndexChild.step a = some b) :
    steinerSeedIndexBatchMachine.step (batchIndexMounted count pop out a) = some (batchIndexMounted count pop out b) := by
  have tagging := batchIndexTag.step_embedded_return .collect (base := BatchIndexChild.m) (host := batchIndexCode) (fun _ => rfl) step
  have embedding := StackIndexEmbedding.step_on batchIndexSlots (base := batchIndexCode)
    (batchIndexTapes [] count pop out []) (batchIndexTag.returningConfiguration .collect a)
  rw [tagging] at embedding
  rcases a with ⟨label,reg,tapes⟩
  cases label with
  | none => contradiction
  | some l => exact embedding

private theorem batchIndexMountTapes (count pop out word : List BatchIndexSymbol) (c : BatchIndexChild.Cfg)
    (shape : c.stk = ![word,[],[],[],[]]) :
    (batchIndexMounted count pop out c).stk = batchIndexTapes word count pop out [] := by
  change StackIndexEmbedding.tapesAt batchIndexSlots (fun i => (c.stk i).map id) (batchIndexTapes [] count pop out []) = _
  funext j
  by_cases used : ∃ i, batchIndexSlots i = j
  · obtain ⟨i,rfl⟩ := used
    rw [StackIndexEmbedding.tapesAt_image,List.map_id,shape]
    fin_cases i <;> rfl
  · have absent : ∀ i, batchIndexSlots i ≠ j := fun i eq => used ⟨i,eq⟩
    rw [StackIndexEmbedding.tapesAt_extra _ _ _ absent]
    have outSlot : j ≠ 0 := fun same => absent 0 same.symm
    have what := congrFun (batchIndexUpdate0 [] count pop out [] word) j
    rw [Function.update_of_ne outSlot] at what
    exact what

private theorem batchIndexMountInit (count pop out word : List BatchIndexSymbol) :
    batchIndexMounted count pop out (initList BatchIndexChild word) =
      batchIndexCfg (some batchIndexStart) word count pop out [] := by
  apply congrArg (fun stk : Fin 9 → List BatchIndexSymbol =>
    (⟨some batchIndexStart,batchIndexInitial,stk⟩ : steinerSeedIndexBatchMachine.Cfg))
  exact batchIndexMountTapes count pop out word _ (by funext i; fin_cases i <;> rfl)

private theorem batchIndexMountHalt (count pop out word : List BatchIndexSymbol) :
    batchIndexMounted count pop out (haltList BatchIndexChild word) =
      batchIndexCfg (some .collect) word count pop out [] := by
  apply congrArg (fun stk : Fin 9 → List BatchIndexSymbol =>
    (⟨some .collect,batchIndexInitial,stk⟩ : steinerSeedIndexBatchMachine.Cfg))
  exact batchIndexMountTapes count pop out word _ (by funext i; fin_cases i <;> rfl)

private noncomputable def batchIndexSample (count N : ℕ) (bits : List Bool) (out : List BatchIndexSymbol) :
    BatchIndexRun (batchIndexCfg (some batchIndexStart) (batchIndexMarks N++batchIndexField::bits.map batchIndexBit)
      (batchIndexMarks count) (batchIndexMarks N) out [])
      (batchIndexCfg (some .collect) (steinerSeedRejectionAnswer (N,bits)) (batchIndexMarks count) (batchIndexMarks N) out [])
      (11*(N+1+bits.length)) := by
  let frame := encodeSteinerUnarySeedRejection (N,bits)
  let answer := steinerSeedRejectionAnswer (N,bits)
  let mounted := batchIndexMounted (batchIndexMarks count) (batchIndexMarks N) out
  have run : EvalsToInTime BatchIndexChild.step (initList BatchIndexChild frame) (some (haltList BatchIndexChild answer))
      (11*frame.length) := steinerUnarySeedRejectionMachine_run (N,bits)
  have moved := iterate_map_some (base := BatchIndexChild.step) mounted
    (fun move => batchIndexMountStep (batchIndexMarks count) (batchIndexMarks N) out move) run.steps run.evals_in_steps
  change (flip bind steinerSeedIndexBatchMachine.step)^[run.steps]
    (some (batchIndexMounted (batchIndexMarks count) (batchIndexMarks N) out (initList BatchIndexChild frame))) =
    some (batchIndexMounted (batchIndexMarks count) (batchIndexMarks N) out (haltList BatchIndexChild answer)) at moved
  rw [batchIndexMountInit,batchIndexMountHalt] at moved
  refine ⟨⟨run.steps,moved⟩,run.steps_le_m.trans ?_⟩
  change 11*(batchIndexMarks N++batchIndexField::bits.map batchIndexBit).length ≤ _
  simp only [batchIndexMarks,List.length_append,List.length_replicate,List.length_cons,List.length_map]
  omega

private theorem batchIndexCollectStep (tag : BatchIndexSymbol) (rest count pop out : List BatchIndexSymbol)
    (different : tag ≠ batchIndexRowEnd) :
    steinerSeedIndexBatchMachine.step (batchIndexCfg (some .collect) (tag::rest) count pop out []) =
      some (batchIndexCfg (some .collect) rest count pop (tag::out) []) := by
  have apart : decide (some tag = some batchIndexRowEnd) = false := by
    simp [different]
  simp only [FinTM2.step,steinerSeedIndexBatchMachine,batchIndexCfg,TM2.step,TM2.stepAux,
    batchIndexProgram,batchIndexPop,batchIndexKeep,batchIndexNext,batchIndexUpdate0,batchIndexUpdate7]
  change some (bif decide (some tag = some batchIndexRowEnd) then _ else _) = _
  rw [apart]
  rfl

private theorem batchIndexCollectEnd (rest count pop out : List BatchIndexSymbol) :
    steinerSeedIndexBatchMachine.step (batchIndexCfg (some .collect) (batchIndexRowEnd::rest) count pop out []) =
      some (batchIndexCfg (some .draw) rest count pop (batchIndexRowEnd::out) []) := by
  simp only [FinTM2.step,steinerSeedIndexBatchMachine,batchIndexCfg,TM2.step,TM2.stepAux,
    batchIndexProgram,batchIndexPop,batchIndexKeep,batchIndexNext,batchIndexUpdate0,batchIndexUpdate7]
  rfl

private def batchIndexCollect (payload rest count pop out : List BatchIndexSymbol)
    (absent : batchIndexRowEnd ∉ payload) :
    BatchIndexRun (batchIndexCfg (some .collect) (payload++batchIndexRowEnd::rest) count pop out [])
      (batchIndexCfg (some .draw) rest count pop ((payload++[batchIndexRowEnd]).reverse++out) []) (payload.length+1) := by
  induction payload generalizing out with
  | nil => exact batchIndexOne (batchIndexCollectEnd rest count pop out)
  | cons tag word ih =>
    have facts : tag ≠ batchIndexRowEnd ∧ batchIndexRowEnd ∉ word := by
      simpa only [List.mem_cons,not_or,ne_eq,eq_comm] using absent
    have step := batchIndexOne (batchIndexCollectStep tag (word++batchIndexRowEnd::rest) count pop out facts.1)
    simpa only [List.cons_append,List.reverse_cons,List.append_assoc,List.singleton_append,List.nil_append,
      List.length_cons,Nat.add_assoc,Nat.add_left_comm] using batchIndexThen step (ih (tag::out) facts.2)

private theorem batchIndexPayloadSeparated {N : ℕ} (value : Fin N × ℕ) :
    batchIndexRowEnd ∉ batchIndexPayload value := by
  simp [batchIndexPayload,batchIndexRowEnd,batchIndexBit,batchIndexField,List.mem_replicate]

private def batchIndexCollectRow {N : ℕ} (value : Fin N × ℕ) (rest count pop out : List BatchIndexSymbol) :
    BatchIndexRun (batchIndexCfg (some .collect) (encodeSteinerSeedIndexRow value++rest) count pop out [])
      (batchIndexCfg (some .draw) rest count pop ((encodeSteinerSeedIndexRow value).reverse++out) [])
      (encodeSteinerSeedIndexRow value).length := by
  simpa only [encodeSteinerSeedIndexRow,List.append_assoc,List.singleton_append,List.length_append,List.length_singleton] using
    batchIndexCollect (batchIndexPayload value) rest count pop out (batchIndexPayloadSeparated value)

private def batchIndexFinish (N : ℕ) (bits out : List BatchIndexSymbol) :
    BatchIndexRun (batchIndexCfg (some .draw) bits [] (batchIndexMarks N) out [])
      (batchIndexCfg none (out.reverse++batchIndexMark::bits) [] [] [] []) (N+out.length+3) := by
  have marker : steinerSeedIndexBatchMachine.step (batchIndexCfg (some .draw) bits [] (batchIndexMarks N) out []) =
      some (batchIndexCfg (some .clearPopulation) (batchIndexMark::bits) [] (batchIndexMarks N) out []) := by
    simp only [FinTM2.step,steinerSeedIndexBatchMachine,batchIndexCfg,TM2.step,TM2.stepAux,
      batchIndexProgram,batchIndexPop,batchIndexNext,batchIndexUpdate5,batchIndexUpdate0]
    rfl
  have clear : BatchIndexRun (batchIndexCfg (some .clearPopulation) (batchIndexMark::bits) [] (batchIndexMarks N) out [])
      (batchIndexCfg (some .finish) (batchIndexMark::bits) [] [] out []) ((batchIndexMarks N).length+1) := by
    refine batchIndexErase (fun pop => batchIndexCfg (some .clearPopulation) (batchIndexMark::bits) [] pop out []) _ ?_ ?_ _
    · intro tag src
      simp only [FinTM2.step,steinerSeedIndexBatchMachine,batchIndexCfg,TM2.step,TM2.stepAux,
        batchIndexProgram,batchIndexDiscard,batchIndexPop,batchIndexNext,batchIndexUpdate6]
      rfl
    · simp only [FinTM2.step,steinerSeedIndexBatchMachine,batchIndexCfg,TM2.step,TM2.stepAux,
        batchIndexProgram,batchIndexDiscard,batchIndexPop,batchIndexNext,batchIndexUpdate6]
      rfl
  have restore : BatchIndexRun (batchIndexCfg (some .finish) (batchIndexMark::bits) [] [] out [])
      (batchIndexCfg none (out.reverse++batchIndexMark::bits) [] [] [] []) (out.length+1) := by
    refine batchIndexMove (fun src dst => batchIndexCfg (some .finish) dst [] [] src [])
      (fun dst => batchIndexCfg none dst [] [] [] []) ?_ ?_ out _
    · intro tag src dst
      simp only [FinTM2.step,steinerSeedIndexBatchMachine,batchIndexCfg,TM2.step,TM2.stepAux,
        batchIndexProgram,batchIndexCopy,batchIndexPop,batchIndexKeep,batchIndexNext,batchIndexUpdate7,batchIndexUpdate0]
      rfl
    · intro dst
      simp only [FinTM2.step,steinerSeedIndexBatchMachine,batchIndexCfg,TM2.step,TM2.stepAux,
        batchIndexProgram,batchIndexCopy,batchIndexPop,batchIndexKeep,batchIndexNext,batchIndexStop,batchIndexUpdate7]
      rfl
  simp only [batchIndexMarks,List.length_replicate] at clear
  exact batchIndexRelax (batchIndexThen (batchIndexThen (batchIndexOne marker) clear) restore) (by omega)

private def batchIndexReject (count N : ℕ) (out : List BatchIndexSymbol) :
    BatchIndexRun (batchIndexCfg (some .collect) [] (batchIndexMarks count) (batchIndexMarks N) out [])
      (batchIndexCfg none [] [] [] [] []) (count+N+out.length+4) := by
  have empty : steinerSeedIndexBatchMachine.step (batchIndexCfg (some .collect) [] (batchIndexMarks count) (batchIndexMarks N) out []) =
      some (batchIndexCfg (some .rejectCount) [] (batchIndexMarks count) (batchIndexMarks N) out []) := by
    simp only [FinTM2.step,steinerSeedIndexBatchMachine,batchIndexCfg,TM2.step,TM2.stepAux,
      batchIndexProgram,batchIndexPop,batchIndexKeep,batchIndexNext,batchIndexUpdate0]
    rfl
  have counts : BatchIndexRun (batchIndexCfg (some .rejectCount) [] (batchIndexMarks count) (batchIndexMarks N) out [])
      (batchIndexCfg (some .rejectPopulation) [] [] (batchIndexMarks N) out []) ((batchIndexMarks count).length+1) := by
    refine batchIndexErase (fun src => batchIndexCfg (some .rejectCount) [] src (batchIndexMarks N) out []) _ ?_ ?_ _
    · intro tag rest
      simp only [FinTM2.step,steinerSeedIndexBatchMachine,batchIndexCfg,TM2.step,TM2.stepAux,
        batchIndexProgram,batchIndexDiscard,batchIndexPop,batchIndexNext,batchIndexUpdate5]
      rfl
    · simp only [FinTM2.step,steinerSeedIndexBatchMachine,batchIndexCfg,TM2.step,TM2.stepAux,
        batchIndexProgram,batchIndexDiscard,batchIndexPop,batchIndexNext,batchIndexUpdate5]
      rfl
  have pop : BatchIndexRun (batchIndexCfg (some .rejectPopulation) [] [] (batchIndexMarks N) out [])
      (batchIndexCfg (some .rejectRows) [] [] [] out []) ((batchIndexMarks N).length+1) := by
    refine batchIndexErase (fun src => batchIndexCfg (some .rejectPopulation) [] [] src out []) _ ?_ ?_ _
    · intro tag rest
      simp only [FinTM2.step,steinerSeedIndexBatchMachine,batchIndexCfg,TM2.step,TM2.stepAux,
        batchIndexProgram,batchIndexDiscard,batchIndexPop,batchIndexNext,batchIndexUpdate6]
      rfl
    · simp only [FinTM2.step,steinerSeedIndexBatchMachine,batchIndexCfg,TM2.step,TM2.stepAux,
        batchIndexProgram,batchIndexDiscard,batchIndexPop,batchIndexNext,batchIndexUpdate6]
      rfl
  have clear : BatchIndexRun (batchIndexCfg (some .rejectRows) [] [] [] out []) (batchIndexCfg none [] [] [] [] []) (out.length+1) := by
    refine batchIndexErase (fun src => batchIndexCfg (some .rejectRows) [] [] [] src []) _ ?_ ?_ _
    · intro tag rest
      simp only [FinTM2.step,steinerSeedIndexBatchMachine,batchIndexCfg,TM2.step,TM2.stepAux,
        batchIndexProgram,batchIndexDiscard,batchIndexPop,batchIndexNext,batchIndexStop,batchIndexUpdate7]
      rfl
    · simp only [FinTM2.step,steinerSeedIndexBatchMachine,batchIndexCfg,TM2.step,TM2.stepAux,
        batchIndexProgram,batchIndexDiscard,batchIndexPop,batchIndexNext,batchIndexStop,batchIndexUpdate7]
      rfl
  simp only [batchIndexMarks,List.length_replicate] at counts pop
  exact batchIndexRelax (batchIndexThen (batchIndexThen (batchIndexOne empty) counts) (batchIndexThen pop clear)) (by omega)

private theorem batchIndexRowBound {N : ℕ} {bits rest : List Bool} {value : Fin N × ℕ}
    (read : consumeFairIndex N bits = some (value,rest)) :
    (encodeSteinerSeedIndexRow value).length ≤ bits.length+2 := by
  rcases value with ⟨index,k⟩
  rw [batchIndexRowLength]
  have length := (consumeFairIndex_suffix read).1
  by_cases width : 0 < uniformProposalWidth N
  · have rej := Nat.mul_le_mul_right k (show 1 ≤ uniformProposalWidth N by omega)
    rw [Nat.one_mul] at rej
    rw [Nat.mul_succ] at length
    omega
  · have positive : 0 < N := Nat.zero_lt_of_lt index.isLt
    rw [consumeFairIndex,dite_eq_right width,dite_eq_left positive] at read
    have count := congrArg (fun value : (Fin N × ℕ) × List Bool => value.1.2) (Option.some.inj read)
    change 0 = k at count
    omega

/-- A successful batch has precisely the requested number of indices
and a suffix no longer than the supplied tape. -/
theorem consumeSteinerSeedIndices_sizes {N count : ℕ} {bits rest : List Bool} {rows : List (Fin N × ℕ)}
    (read : consumeSteinerSeedIndices N count bits = some (rows,rest)) :
    rows.length = count ∧ rest.length ≤ bits.length := by
  induction count generalizing bits rest rows with
  | zero =>
    simp only [consumeSteinerSeedIndices,Option.some.injEq,Prod.mk.injEq] at read
    obtain ⟨rfl,rfl⟩ := read
    exact ⟨rfl,le_rfl⟩
  | succ count ih =>
    cases first : consumeFairIndex N bits with
    | none => simp [consumeSteinerSeedIndices,first] at read
    | some value =>
      rcases value with ⟨index,tail⟩
      simp only [consumeSteinerSeedIndices,first,Option.bind_some,Option.map_eq_some_iff] at read
      obtain ⟨⟨values,suffix⟩,more,equal⟩ := read
      cases equal
      obtain ⟨number,length⟩ := ih more
      have consumed := (consumeFairIndex_suffix first).1
      exact ⟨by simp [number], length.trans (by omega)⟩

private noncomputable def batchIndexLoop (N count : ℕ) (bits : List Bool) (out : List BatchIndexSymbol) :
    let result := ((consumeSteinerSeedIndices N count bits).map (fun (rows,tail) =>
      out.reverse++(rows.flatMap encodeSteinerSeedIndexRow++batchIndexMark::tail.map batchIndexBit))).getD []
    BatchIndexRun (batchIndexCfg (some .draw) (bits.map batchIndexBit) (batchIndexMarks count) (batchIndexMarks N) out [])
      (batchIndexCfg none result [] [] [] []) (16*(N+bits.length+4)*count+N+out.length+5) := by
  dsimp only
  induction count generalizing bits out with
  | zero =>
    simp only [consumeSteinerSeedIndices,Option.map_some,Option.getD_some,List.flatMap_nil,List.nil_append,
      batchIndexMarks,List.replicate_zero,Nat.mul_zero,Nat.zero_add]
    have finish := batchIndexFinish N (bits.map batchIndexBit) out
    exact batchIndexRelax finish (by omega)
  | succ count ih =>
    have prepared := batchIndexDrawStart count N (bits.map batchIndexBit) out
    have draw := batchIndexSample count N bits out
    cases pick : consumeFairIndex N bits with
    | none =>
      rw [batchIndexRead_none pick] at draw
      simp only [consumeSteinerSeedIndices,pick,Option.bind_none,Option.map_none,Option.getD_none]
      have run := batchIndexThen (batchIndexThen prepared draw) (batchIndexReject count N out)
      have paid : count ≤ 16*(N+bits.length+4)*count := by
        simpa only [Nat.one_mul] using Nat.mul_le_mul_right count (show 1 ≤ 16*(N+bits.length+4) by omega)
      refine batchIndexRelax run ?_
      rw [Nat.mul_succ]
      omega
    | some got =>
      rcases got with ⟨value,rest⟩
      rw [batchIndexRead_eq pick] at draw
      let row := encodeSteinerSeedIndexRow value
      let saved := row.reverse++out
      have collect := batchIndexCollectRow value (rest.map batchIndexBit) (batchIndexMarks count) (batchIndexMarks N) out
      have remaining := ih rest saved
      have run := batchIndexThen (batchIndexThen (batchIndexThen prepared draw) collect) remaining
      have size : saved.length = row.length+out.length := by simp [saved]
      have payRow : row.length ≤ bits.length+2 := batchIndexRowBound pick
      have left := (consumeFairIndex_suffix pick).1
      have clocks : 16*(N+rest.length+4)*count ≤ 16*(N+bits.length+4)*count :=
        Nat.mul_le_mul_right count (by omega)
      have time : 2*N+3+11*(N+1+bits.length)+row.length+
          (16*(N+rest.length+4)*count+N+saved.length+5) ≤ 16*(N+bits.length+4)*(count+1)+N+out.length+5 := by
        rw [size,Nat.mul_succ (16*(N+bits.length+4)) count]
        omega
      have done := batchIndexRelax run time
      simp only [consumeSteinerSeedIndices,pick,Option.bind_some]
      cases more : consumeSteinerSeedIndices N count rest with
      | none => simpa only [more,Option.map_none,Option.getD_none] using done
      | some final =>
        rcases final with ⟨rows,tail⟩
        simpa only [more,Option.map_some,Option.getD_some,saved,row,List.reverse_append,List.reverse_reverse,
          List.flatMap_cons,List.append_assoc] using done

private theorem batchIndexInit (word : List BatchIndexSymbol) :
    initList steinerSeedIndexBatchMachine word = batchIndexCfg (some .count) word [] [] [] [] := by
  apply congrArg (fun tapes : Fin 9 → List BatchIndexSymbol =>
    (⟨some .count,batchIndexInitial,tapes⟩ : steinerSeedIndexBatchMachine.Cfg))
  funext i
  fin_cases i <;> rfl

private theorem batchIndexHalt (word : List BatchIndexSymbol) :
    haltList steinerSeedIndexBatchMachine word = batchIndexCfg none word [] [] [] [] := by
  apply congrArg (fun tapes : Fin 9 → List BatchIndexSymbol =>
    (⟨none,batchIndexInitial,tapes⟩ : steinerSeedIndexBatchMachine.Cfg))
  funext i
  fin_cases i <;> rfl

/-- The complete batch agrees with successive source rejection draws,
including an early or a late exhaustion of the finite tape. -/
noncomputable def steinerSeedIndexBatchMachine_run (request : ℕ × ℕ × List Bool) :
    let word := encodeSteinerSeedIndexBatch request
    let X := word.length
    TM2OutputsInTime steinerSeedIndexBatchMachine word (some (steinerSeedIndexBatchAnswer request)) (16*X^2+34*X+5) := by
  obtain ⟨count,N,bits⟩ := request
  let word := encodeSteinerSeedIndexBatch (count,N,bits)
  let X := word.length
  have length : X = count+N+bits.length+2 := by
    simp only [X,word,encodeSteinerSeedIndexBatch,batchIndexMarks,List.length_append,List.length_cons,
      List.length_replicate,List.length_map]
    omega
  have a := batchIndexLoadCount count (batchIndexMarks N++batchIndexField::bits.map batchIndexBit)
  have b := batchIndexLoadPopulation count N (bits.map batchIndexBit)
  have c := batchIndexLoop N count bits []
  simp only [List.reverse_nil,List.nil_append,List.length_nil,Nat.add_zero] at c
  have run := batchIndexThen (batchIndexThen a b) c
  change BatchIndexRun (initList steinerSeedIndexBatchMachine word)
    (haltList steinerSeedIndexBatchMachine (steinerSeedIndexBatchAnswer (count,N,bits))) (16*X^2+34*X+5)
  rw [batchIndexInit,batchIndexHalt]
  have mult := Nat.mul_le_mul (show 16*(N+bits.length+4) ≤ 16*(X+2) by omega) (show count ≤ X by omega)
  have terms : 16*(X+2)*X = 16*X^2+32*X := by ring
  rw [terms] at mult
  refine batchIndexRelax run ?_
  omega

/-- The complete index batch is polynomial in the two unary counts
and the finite tape length. -/
noncomputable def steinerSeedIndexBatchMachine_polytime :
    TM2ComputableInPolyTime encodeSteinerSeedIndexBatch id steinerSeedIndexBatchAnswer where
  tm := steinerSeedIndexBatchMachine
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time := Polynomial.C 16*Polynomial.X^2+Polynomial.C 34*Polynomial.X+Polynomial.C 5
  outputsFun request := by
    simpa only [Equiv.refl,List.map_id_fun,id_eq,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,
      Polynomial.eval_C,Polynomial.eval_X] using steinerSeedIndexBatchMachine_run request

end OnlineReachabilityPreservers
