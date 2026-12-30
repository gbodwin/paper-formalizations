import OnlineReachabilityPreservers.SteinerStackReturn
import OnlineReachabilityPreservers.SteinerBitReader

/-! Read a sequence of fixed-width big-endian seed words on a finite stack machine. -/

namespace OnlineReachabilityPreservers

open StateTransition Turing Turing.TM2.Stmt

/-- Read the decoder's fixed-width prefix before its variable-length rejection stages. -/
def consumeSteinerSeedWords (width : ℕ) : ℕ → List Bool → Option (List (Fin (2^width)) × List Bool)
  | 0,bits => some ([],bits)
  | count+1,bits => (consumeFairWord width bits).bind fun (word,rest) =>
      (consumeSteinerSeedWords width count rest).map fun (words,tail) => (word::words,tail)

abbrev SteinerSeedWordsSymbol := Bool ⊕ Option Bool

private abbrev SeedWordsSymbol := SteinerSeedWordsSymbol

private def seedWordsMarker : SeedWordsSymbol := Sum.inr none
private def seedWordsHeaderEnd : SeedWordsSymbol := Sum.inl true
private def seedWordsRowsEnd : SeedWordsSymbol := Sum.inl false
private def seedWordsBit (bit : Bool) : SeedWordsSymbol := Sum.inr (some bit)
private def seedWordsMarks (k : ℕ) : List SeedWordsSymbol := List.replicate k seedWordsMarker

private inductive SeedWordsLabel where
  | count | width | row | bit | restoreWidth | clearWidth | restoreRows
  | rejectCount | rejectWidth | rejectUsed | rejectRows
  deriving DecidableEq

private instance : Fintype SeedWordsLabel where
  elems := {.count,.width,.row,.bit,.restoreWidth,.clearWidth,.restoreRows,.rejectCount,.rejectWidth,.rejectUsed,.rejectRows}
  complete label := by cases label <;> decide

private abbrev SeedWordsRegister := Option SeedWordsSymbol
private abbrev SeedWordsCode := StackMachineTag.Program (Fin 5) SeedWordsSymbol SeedWordsLabel SeedWordsRegister

private def seedWordsNext (label : SeedWordsLabel) : SeedWordsCode :=
  load (fun _ => none) (goto fun _ => label)

private def seedWordsStop : SeedWordsCode := load (fun _ => none) halt
private def seedWordsPop (slot : Fin 5) (rest : SeedWordsCode) : SeedWordsCode := pop slot (fun _ seen => seen) rest
private def seedWordsKeep (slot : Fin 5) (rest : SeedWordsCode) : SeedWordsCode :=
  push slot (fun seen => seen.getD seedWordsMarker) rest

private def seedWordsDrop (slot : Fin 5) (again : SeedWordsLabel) (finish : SeedWordsCode) : SeedWordsCode :=
  seedWordsPop slot <| branch Option.isSome (seedWordsNext again) finish

private def seedWordsCopy (src dst : Fin 5) (again : SeedWordsLabel) (finish : SeedWordsCode) : SeedWordsCode :=
  seedWordsPop src <| branch Option.isSome (seedWordsKeep dst (seedWordsNext again)) finish

private def seedWordsHeader (dst : Fin 5) (again next : SeedWordsLabel) : SeedWordsCode :=
  seedWordsPop 0 <| branch (fun seen => seen == some seedWordsMarker)
    (seedWordsKeep dst (seedWordsNext again)) (seedWordsNext next)

private def seedWordsProgram : SeedWordsLabel → SeedWordsCode
  | .count => seedWordsHeader 1 .count .width
  | .width => seedWordsHeader 2 .width .row
  | .row => seedWordsPop 1 <| branch Option.isSome (seedWordsNext .bit)
      (push 4 (fun _ => seedWordsRowsEnd) (seedWordsNext .clearWidth))
  | .bit => seedWordsPop 2 <| branch Option.isSome
      (seedWordsPop 0 <| branch Option.isSome
        (seedWordsKeep 4 <| push 3 (fun _ => seedWordsMarker) (seedWordsNext .bit))
        (seedWordsNext .rejectCount))
      (push 4 (fun _ => seedWordsMarker) (seedWordsNext .restoreWidth))
  | .restoreWidth => seedWordsCopy 3 2 .restoreWidth (seedWordsNext .row)
  | .clearWidth => seedWordsDrop 2 .clearWidth (seedWordsNext .restoreRows)
  | .restoreRows => seedWordsCopy 4 0 .restoreRows seedWordsStop
  | .rejectCount => seedWordsDrop 1 .rejectCount (seedWordsNext .rejectWidth)
  | .rejectWidth => seedWordsDrop 2 .rejectWidth (seedWordsNext .rejectUsed)
  | .rejectUsed => seedWordsDrop 3 .rejectUsed (seedWordsNext .rejectRows)
  | .rejectRows => seedWordsDrop 4 .rejectRows seedWordsStop

/-- Run the fixed-width seed-word reads. Work stacks store the row count,
the reusable width, the consumed portion of the width, and the reversed rows. -/
abbrev steinerFixedSeedWordsMachine : FinTM2 where
  K := Fin 5
  k₀ := 0
  k₁ := 0
  Γ _ := SeedWordsSymbol
  Λ := SeedWordsLabel
  main := .count
  σ := SeedWordsRegister
  initialState := none
  m := seedWordsProgram

/-- The two unary headers give the number of words and their common width. -/
def encodeSteinerFixedSeedWords (request : ℕ × ℕ × List Bool) : List SeedWordsSymbol :=
  seedWordsMarks request.1 ++ seedWordsHeaderEnd ::
    (seedWordsMarks request.2.1 ++ seedWordsHeaderEnd :: request.2.2.map seedWordsBit)

/-- Encode each value by its exact big-endian word, preserve the unread
bits, and mark the boundary between the rows and the unread suffix. -/
def encodeSteinerSeedWordRows (w : ℕ) (words : List (Fin (2^w))) (tail : List Bool) : List SeedWordsSymbol :=
  (words.flatMap fun value => (List.ofFn ((uniformBitsEquiv w).symm value)).map seedWordsBit ++ [seedWordsMarker]) ++
    seedWordsRowsEnd :: tail.map seedWordsBit

/-- An empty word signals insufficient bits to read all the specified rows. -/
def steinerFixedSeedWordsAnswer (request : ℕ × ℕ × List Bool) : List SeedWordsSymbol :=
  ((consumeSteinerSeedWords request.2.1 request.1 request.2.2).map (fun (words,tail) =>
    encodeSteinerSeedWordRows request.2.1 words tail)).getD []

private def seedWordsTapes (input count width used out : List SeedWordsSymbol) : Fin 5 → List SeedWordsSymbol :=
  ![input,count,width,used,out]

private def seedWordsCfg (label : Option SeedWordsLabel)
    (input count width used out : List SeedWordsSymbol) : steinerFixedSeedWordsMachine.Cfg :=
  ⟨label,none,seedWordsTapes input count width used out⟩

private abbrev SeedWordsRun (a b : steinerFixedSeedWordsMachine.Cfg) (t : ℕ) :=
  EvalsToInTime steinerFixedSeedWordsMachine.step a (some b) t

private def seedWordsOne {a b : steinerFixedSeedWordsMachine.Cfg}
    (step : steinerFixedSeedWordsMachine.step a = some b) : SeedWordsRun a b 1 := ⟨⟨1,step⟩,le_rfl⟩

private def seedWordsThen {a b c : steinerFixedSeedWordsMachine.Cfg} {x y : ℕ}
    (first : SeedWordsRun a b x) (second : SeedWordsRun b c y) : SeedWordsRun a c (x+y) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ first second

private def seedWordsRelax {a b : steinerFixedSeedWordsMachine.Cfg} {x y : ℕ}
    (trace : SeedWordsRun a b x) (fit : x ≤ y) : SeedWordsRun a b y :=
  ⟨trace.toEvalsTo,trace.steps_le_m.trans fit⟩

private theorem seedWordsUpdate0 (input count width used out new : List SeedWordsSymbol) :
    Function.update (seedWordsTapes input count width used out) 0 new = seedWordsTapes new count width used out := by
  funext i
  fin_cases i <;> simp [seedWordsTapes,Function.update]

private theorem seedWordsUpdate1 (input count width used out new : List SeedWordsSymbol) :
    Function.update (seedWordsTapes input count width used out) 1 new = seedWordsTapes input new width used out := by
  funext i
  fin_cases i <;> simp [seedWordsTapes,Function.update]

private theorem seedWordsUpdate2 (input count width used out new : List SeedWordsSymbol) :
    Function.update (seedWordsTapes input count width used out) 2 new = seedWordsTapes input count new used out := by
  funext i
  fin_cases i <;> simp [seedWordsTapes,Function.update]

private theorem seedWordsUpdate3 (input count width used out new : List SeedWordsSymbol) :
    Function.update (seedWordsTapes input count width used out) 3 new = seedWordsTapes input count width new out := by
  funext i
  fin_cases i <;> simp [seedWordsTapes,Function.update]

private theorem seedWordsUpdate4 (input count width used out new : List SeedWordsSymbol) :
    Function.update (seedWordsTapes input count width used out) 4 new = seedWordsTapes input count width used new := by
  funext i
  fin_cases i <;> simp [seedWordsTapes,Function.update]

private def seedWordsLoad
    (start finish : ℕ → List SeedWordsSymbol → steinerFixedSeedWordsMachine.Cfg)
    (step : ∀ saved tail, steinerFixedSeedWordsMachine.step (start saved (seedWordsMarker::tail)) = some (start (saved+1) tail))
    (last : ∀ saved tail, steinerFixedSeedWordsMachine.step (start saved (seedWordsHeaderEnd::tail)) = some (finish saved tail))
    (k saved : ℕ) (tail : List SeedWordsSymbol) :
    SeedWordsRun (start saved (seedWordsMarks k++seedWordsHeaderEnd::tail))
      (finish (k+saved) tail) (k+1) := by
  induction k generalizing saved with
  | zero => exact seedWordsOne (by simpa only [seedWordsMarks,List.replicate_zero,List.nil_append,Nat.zero_add] using last saved tail)
  | succ k ih =>
    have trace := seedWordsThen (seedWordsOne (step saved (seedWordsMarks k++seedWordsHeaderEnd::tail))) (ih (saved+1))
    simpa only [seedWordsMarks,List.replicate_succ,List.cons_append,Nat.add_right_comm,Nat.add_left_comm,Nat.add_assoc] using trace

private def seedWordsLoadCount (count : ℕ) (tail : List SeedWordsSymbol) :
    SeedWordsRun (seedWordsCfg (some .count) (seedWordsMarks count++seedWordsHeaderEnd::tail) [] [] [] [])
      (seedWordsCfg (some .width) tail (seedWordsMarks count) [] [] []) (count+1) := by
  have trace := seedWordsLoad (fun a input => seedWordsCfg (some .count) input (seedWordsMarks a) [] [] [])
    (fun a input => seedWordsCfg (some .width) input (seedWordsMarks a) [] [] []) ?_ ?_ count 0 tail
  · exact trace
  · intro saved bits
    simp only [FinTM2.step,steinerFixedSeedWordsMachine,seedWordsCfg,TM2.step,TM2.stepAux,seedWordsProgram,
      seedWordsHeader,seedWordsPop,seedWordsKeep,seedWordsNext,seedWordsUpdate0,seedWordsUpdate1]
    rfl
  · intro saved bits
    simp only [FinTM2.step,steinerFixedSeedWordsMachine,seedWordsCfg,TM2.step,TM2.stepAux,seedWordsProgram,
      seedWordsHeader,seedWordsPop,seedWordsKeep,seedWordsNext,seedWordsUpdate0]
    rfl

private def seedWordsLoadWidth (count w : ℕ) (tail : List SeedWordsSymbol) :
    SeedWordsRun (seedWordsCfg (some .width) (seedWordsMarks w++seedWordsHeaderEnd::tail) (seedWordsMarks count) [] [] [])
      (seedWordsCfg (some .row) tail (seedWordsMarks count) (seedWordsMarks w) [] []) (w+1) := by
  have trace := seedWordsLoad (fun a input => seedWordsCfg (some .width) input (seedWordsMarks count) (seedWordsMarks a) [] [])
    (fun a input => seedWordsCfg (some .row) input (seedWordsMarks count) (seedWordsMarks a) [] []) ?_ ?_ w 0 tail
  · exact trace
  · intro saved bits
    simp only [FinTM2.step,steinerFixedSeedWordsMachine,seedWordsCfg,TM2.step,TM2.stepAux,seedWordsProgram,
      seedWordsHeader,seedWordsPop,seedWordsKeep,seedWordsNext,seedWordsUpdate0,seedWordsUpdate2]
    rfl
  · intro saved bits
    simp only [FinTM2.step,steinerFixedSeedWordsMachine,seedWordsCfg,TM2.step,TM2.stepAux,seedWordsProgram,
      seedWordsHeader,seedWordsPop,seedWordsKeep,seedWordsNext,seedWordsUpdate0]
    rfl

private def seedWordsMove
    (start : List SeedWordsSymbol → List SeedWordsSymbol → steinerFixedSeedWordsMachine.Cfg)
    (finish : List SeedWordsSymbol → steinerFixedSeedWordsMachine.Cfg)
    (step : ∀ symbol src dst, steinerFixedSeedWordsMachine.step (start (symbol::src) dst) = some (start src (symbol::dst)))
    (last : ∀ dst, steinerFixedSeedWordsMachine.step (start [] dst) = some (finish dst))
    (src dst : List SeedWordsSymbol) :
    SeedWordsRun (start src dst) (finish (src.reverse++dst)) (src.length+1) := by
  induction src generalizing dst with
  | nil => exact seedWordsOne (last dst)
  | cons symbol src ih =>
    simpa only [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,Nat.add_left_comm] using
      seedWordsThen (seedWordsOne (step symbol src dst)) (ih (symbol::dst))

private def seedWordsErase
    (start : List SeedWordsSymbol → steinerFixedSeedWordsMachine.Cfg)
    (finish : steinerFixedSeedWordsMachine.Cfg)
    (step : ∀ symbol rest, steinerFixedSeedWordsMachine.step (start (symbol::rest)) = some (start rest))
    (last : steinerFixedSeedWordsMachine.step (start []) = some finish) (src : List SeedWordsSymbol) :
    SeedWordsRun (start src) finish (src.length+1) := by
  induction src with
  | nil => exact seedWordsOne last
  | cons symbol src ih =>
    simpa only [List.length_cons,Nat.add_left_comm] using seedWordsThen (seedWordsOne (step symbol src)) ih

private def seedWordsRowStart (input : List SeedWordsSymbol) (count width : ℕ) (out : List SeedWordsSymbol) :
    SeedWordsRun (seedWordsCfg (some .row) input (seedWordsMarks (count+1)) (seedWordsMarks width) [] out)
      (seedWordsCfg (some .bit) input (seedWordsMarks count) (seedWordsMarks width) [] out) 1 := by
  apply seedWordsOne
  simp only [FinTM2.step,steinerFixedSeedWordsMachine,seedWordsCfg,TM2.step,TM2.stepAux,seedWordsProgram,
    seedWordsPop,seedWordsNext,seedWordsUpdate1]
  rfl

private def seedWordsShift (count rem used : ℕ) (word tail : List Bool) (out : List SeedWordsSymbol) :
    SeedWordsRun (seedWordsCfg (some .bit) ((word++tail).map seedWordsBit) (seedWordsMarks count)
        (seedWordsMarks (word.length+rem)) (seedWordsMarks used) out)
      (seedWordsCfg (some .bit) (tail.map seedWordsBit) (seedWordsMarks count)
        (seedWordsMarks rem) (seedWordsMarks (word.length+used)) ((word.map seedWordsBit).reverse++out)) word.length := by
  induction word generalizing used out with
  | nil =>
    simp only [List.length_nil,Nat.zero_add,List.nil_append,List.map_nil,List.reverse_nil]
    exact ⟨⟨0,rfl⟩,le_rfl⟩
  | cons bit word ih =>
    have tick : steinerFixedSeedWordsMachine.step
        (seedWordsCfg (some .bit) (seedWordsBit bit::(word++tail).map seedWordsBit) (seedWordsMarks count)
          (seedWordsMarks (word.length+rem+1)) (seedWordsMarks used) out) =
        some (seedWordsCfg (some .bit) ((word++tail).map seedWordsBit) (seedWordsMarks count)
          (seedWordsMarks (word.length+rem)) (seedWordsMarks (used+1)) (seedWordsBit bit::out)) := by
      simp only [FinTM2.step,steinerFixedSeedWordsMachine,seedWordsCfg,TM2.step,TM2.stepAux,seedWordsProgram,
        seedWordsPop,seedWordsKeep,seedWordsNext,seedWordsUpdate2,seedWordsUpdate0,seedWordsUpdate4,seedWordsUpdate3]
      rfl
    have trace := seedWordsThen (seedWordsOne tick) (ih (used+1) (seedWordsBit bit::out))
    simpa only [List.cons_append,List.map_cons,List.length_cons,List.reverse_cons,List.append_assoc,
      List.singleton_append,List.nil_append,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using trace

private def seedWordsWordEnd (input count used out : List SeedWordsSymbol) :
    SeedWordsRun (seedWordsCfg (some .bit) input count [] used out)
      (seedWordsCfg (some .restoreWidth) input count [] used (seedWordsMarker::out)) 1 := by
  apply seedWordsOne
  simp only [FinTM2.step,steinerFixedSeedWordsMachine,seedWordsCfg,TM2.step,TM2.stepAux,seedWordsProgram,
    seedWordsPop,seedWordsNext,seedWordsUpdate2,seedWordsUpdate4]
  rfl

private def seedWordsRestoreWidth (input count used out width : List SeedWordsSymbol) :
    SeedWordsRun (seedWordsCfg (some .restoreWidth) input count width used out)
      (seedWordsCfg (some .row) input count (used.reverse++width) [] out) (used.length+1) := by
  refine seedWordsMove (fun src dst => seedWordsCfg (some .restoreWidth) input count dst src out)
    (fun dst => seedWordsCfg (some .row) input count dst [] out) ?_ ?_ used width
  · intro symbol src dst
    simp only [FinTM2.step,steinerFixedSeedWordsMachine,seedWordsCfg,TM2.step,TM2.stepAux,seedWordsProgram,
      seedWordsCopy,seedWordsPop,seedWordsKeep,seedWordsNext,seedWordsUpdate3,seedWordsUpdate2]
    rfl
  · intro dst
    simp only [FinTM2.step,steinerFixedSeedWordsMachine,seedWordsCfg,TM2.step,TM2.stepAux,seedWordsProgram,
      seedWordsCopy,seedWordsPop,seedWordsKeep,seedWordsNext,seedWordsUpdate3]
    rfl

private def seedWordsCompleteRow (count w : ℕ) (word tail : List Bool) (out : List SeedWordsSymbol)
    (exactWidth : word.length = w) :
    SeedWordsRun (seedWordsCfg (some .row) ((word++tail).map seedWordsBit) (seedWordsMarks (count+1)) (seedWordsMarks w) [] out)
      (seedWordsCfg (some .row) (tail.map seedWordsBit) (seedWordsMarks count) (seedWordsMarks w) []
        (seedWordsMarker::((word.map seedWordsBit).reverse++out))) (2*w+3) := by
  have first := seedWordsRowStart ((word++tail).map seedWordsBit) count w out
  have shift := seedWordsShift count 0 0 word tail out
  rw [Nat.add_zero,exactWidth] at shift
  have rowEnd := seedWordsWordEnd (tail.map seedWordsBit) (seedWordsMarks count) (seedWordsMarks w)
    ((word.map seedWordsBit).reverse++out)
  have restore := seedWordsRestoreWidth (tail.map seedWordsBit) (seedWordsMarks count) (seedWordsMarks w)
    (seedWordsMarker::((word.map seedWordsBit).reverse++out)) []
  simp only [seedWordsMarks,List.reverse_replicate,List.append_nil,List.length_replicate] at restore
  have all := seedWordsThen (seedWordsThen first shift) (seedWordsThen rowEnd restore)
  refine seedWordsRelax all ?_
  omega

private def seedWordsFinish (inWord out : List SeedWordsSymbol) (w : ℕ) :
    SeedWordsRun (seedWordsCfg (some .row) inWord [] (seedWordsMarks w) [] out)
      (seedWordsCfg none (out.reverse++seedWordsRowsEnd::inWord) [] [] [] []) (w+out.length+4) := by
  have marker : steinerFixedSeedWordsMachine.step (seedWordsCfg (some .row) inWord [] (seedWordsMarks w) [] out) =
      some (seedWordsCfg (some .clearWidth) inWord [] (seedWordsMarks w) [] (seedWordsRowsEnd::out)) := by
    simp only [FinTM2.step,steinerFixedSeedWordsMachine,seedWordsCfg,TM2.step,TM2.stepAux,seedWordsProgram,
      seedWordsPop,seedWordsNext,seedWordsUpdate1,seedWordsUpdate4]
    rfl
  have clear := seedWordsErase (fun width => seedWordsCfg (some .clearWidth) inWord [] width [] (seedWordsRowsEnd::out))
    (seedWordsCfg (some .restoreRows) inWord [] [] [] (seedWordsRowsEnd::out)) ?_ ?_ (seedWordsMarks w)
  have restore := seedWordsMove (fun src dst => seedWordsCfg (some .restoreRows) dst [] [] [] src)
    (fun dst => seedWordsCfg none dst [] [] [] []) ?_ ?_ (seedWordsRowsEnd::out) inWord
  · simp only [seedWordsMarks,List.length_replicate] at clear
    simp only [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons] at restore
    exact seedWordsRelax (seedWordsThen (seedWordsThen (seedWordsOne marker) clear) restore) (by omega)
  · intro symbol src dst
    simp only [FinTM2.step,steinerFixedSeedWordsMachine,seedWordsCfg,TM2.step,TM2.stepAux,seedWordsProgram,
      seedWordsCopy,seedWordsPop,seedWordsKeep,seedWordsNext,seedWordsUpdate4,seedWordsUpdate0]
    rfl
  · intro dst
    simp only [FinTM2.step,steinerFixedSeedWordsMachine,seedWordsCfg,TM2.step,TM2.stepAux,seedWordsProgram,
      seedWordsCopy,seedWordsPop,seedWordsKeep,seedWordsNext,seedWordsStop,seedWordsUpdate4]
    rfl
  · intro symbol remaining
    simp only [FinTM2.step,steinerFixedSeedWordsMachine,seedWordsCfg,TM2.step,TM2.stepAux,seedWordsProgram,
      seedWordsDrop,seedWordsPop,seedWordsNext,seedWordsUpdate2]
    rfl
  · simp only [FinTM2.step,steinerFixedSeedWordsMachine,seedWordsCfg,TM2.step,TM2.stepAux,seedWordsProgram,
      seedWordsDrop,seedWordsPop,seedWordsNext,seedWordsUpdate2]
    rfl

private def seedWordsReject (count width used out : List SeedWordsSymbol) :
    SeedWordsRun (seedWordsCfg (some .rejectCount) [] count width used out) (seedWordsCfg none [] [] [] [] [])
      (count.length+width.length+used.length+out.length+4) := by
  have counts : SeedWordsRun (seedWordsCfg (some .rejectCount) [] count width used out)
      (seedWordsCfg (some .rejectWidth) [] [] width used out) (count.length+1) := by
    refine seedWordsErase (fun c => seedWordsCfg (some .rejectCount) [] c width used out) _ ?_ ?_ count
    · intro symbol rest
      simp only [FinTM2.step,steinerFixedSeedWordsMachine,seedWordsCfg,TM2.step,TM2.stepAux,seedWordsProgram,
        seedWordsDrop,seedWordsPop,seedWordsNext,seedWordsUpdate1]
      rfl
    · simp only [FinTM2.step,steinerFixedSeedWordsMachine,seedWordsCfg,TM2.step,TM2.stepAux,seedWordsProgram,
        seedWordsDrop,seedWordsPop,seedWordsNext,seedWordsUpdate1]
      rfl
  have widths : SeedWordsRun (seedWordsCfg (some .rejectWidth) [] [] width used out)
      (seedWordsCfg (some .rejectUsed) [] [] [] used out) (width.length+1) := by
    refine seedWordsErase (fun w => seedWordsCfg (some .rejectWidth) [] [] w used out) _ ?_ ?_ width
    · intro symbol rest
      simp only [FinTM2.step,steinerFixedSeedWordsMachine,seedWordsCfg,TM2.step,TM2.stepAux,seedWordsProgram,
        seedWordsDrop,seedWordsPop,seedWordsNext,seedWordsUpdate2]
      rfl
    · simp only [FinTM2.step,steinerFixedSeedWordsMachine,seedWordsCfg,TM2.step,TM2.stepAux,seedWordsProgram,
        seedWordsDrop,seedWordsPop,seedWordsNext,seedWordsUpdate2]
      rfl
  have consumed : SeedWordsRun (seedWordsCfg (some .rejectUsed) [] [] [] used out)
      (seedWordsCfg (some .rejectRows) [] [] [] [] out) (used.length+1) := by
    refine seedWordsErase (fun k => seedWordsCfg (some .rejectUsed) [] [] [] k out) _ ?_ ?_ used
    · intro symbol rest
      simp only [FinTM2.step,steinerFixedSeedWordsMachine,seedWordsCfg,TM2.step,TM2.stepAux,seedWordsProgram,
        seedWordsDrop,seedWordsPop,seedWordsNext,seedWordsUpdate3]
      rfl
    · simp only [FinTM2.step,steinerFixedSeedWordsMachine,seedWordsCfg,TM2.step,TM2.stepAux,seedWordsProgram,
        seedWordsDrop,seedWordsPop,seedWordsNext,seedWordsUpdate3]
      rfl
  have rows : SeedWordsRun (seedWordsCfg (some .rejectRows) [] [] [] [] out) (seedWordsCfg none [] [] [] [] []) (out.length+1) := by
    refine seedWordsErase (fun rows => seedWordsCfg (some .rejectRows) [] [] [] [] rows) _ ?_ ?_ out
    · intro symbol rest
      simp only [FinTM2.step,steinerFixedSeedWordsMachine,seedWordsCfg,TM2.step,TM2.stepAux,seedWordsProgram,
        seedWordsDrop,seedWordsPop,seedWordsNext,seedWordsStop,seedWordsUpdate4]
      rfl
    · simp only [FinTM2.step,steinerFixedSeedWordsMachine,seedWordsCfg,TM2.step,TM2.stepAux,seedWordsProgram,
        seedWordsDrop,seedWordsPop,seedWordsNext,seedWordsStop,seedWordsUpdate4]
      rfl
  exact seedWordsRelax (seedWordsThen (seedWordsThen counts widths) (seedWordsThen consumed rows)) (by omega)

private def seedWordsIncompleteRow (count w : ℕ) (bits : List Bool) (out : List SeedWordsSymbol) (short : bits.length < w) :
    SeedWordsRun (seedWordsCfg (some .row) (bits.map seedWordsBit) (seedWordsMarks (count+1)) (seedWordsMarks w) [] out)
      (seedWordsCfg none [] [] [] [] []) (count+3*w+out.length+6) := by
  let left := w-bits.length-1
  have width : bits.length+(left+1) = w := by dsimp only [left]; omega
  have shift := seedWordsShift count (left+1) 0 bits [] out
  simp only [List.append_nil,List.map_nil,Nat.add_zero,width] at shift
  let rows := (bits.map seedWordsBit).reverse++out
  have endOfBits : steinerFixedSeedWordsMachine.step (seedWordsCfg (some .bit) [] (seedWordsMarks count)
        (seedWordsMarks (left+1)) (seedWordsMarks bits.length) rows) =
      some (seedWordsCfg (some .rejectCount) [] (seedWordsMarks count) (seedWordsMarks left) (seedWordsMarks bits.length) rows) := by
    simp only [FinTM2.step,steinerFixedSeedWordsMachine,seedWordsCfg,TM2.step,TM2.stepAux,seedWordsProgram,
      seedWordsPop,seedWordsKeep,seedWordsNext,seedWordsUpdate2,seedWordsUpdate0]
    rfl
  have cleanup := seedWordsReject (seedWordsMarks count) (seedWordsMarks left) (seedWordsMarks bits.length) rows
  simp only [seedWordsMarks,List.length_replicate,rows,List.length_append,List.length_reverse,List.length_map] at cleanup
  have all := seedWordsThen (seedWordsThen (seedWordsRowStart (bits.map seedWordsBit) count w out) shift)
    (seedWordsThen (seedWordsOne endOfBits) cleanup)
  exact seedWordsRelax all (by omega)

private def seedWordsSplit (w : ℕ) (bits : List Bool) (fits : w ≤ bits.length) :
    {parts : (Fin w → Bool) × List Bool // bits = List.ofFn parts.1 ++ parts.2} := by
  let first := bits.take w
  have len : first.length = w := by simp [first,Nat.min_eq_left fits]
  let codes : Fin w → Bool := fun i => first.get (Fin.cast len.symm i)
  have eq : List.ofFn codes = first := by
    apply List.ext_getElem
    · simp [len]
    · intro i left right
      simp [codes,List.get_eq_getElem]
  exact ⟨(codes,bits.drop w),(by change bits = List.ofFn codes ++ bits.drop w; rw [eq]; exact (List.take_append_drop _ _).symm)⟩

private theorem seedWordsWordShort {w : ℕ} {bits : List Bool} (h : bits.length < w) : consumeFairWord w bits = none := by
  induction w generalizing bits with
  | zero => omega
  | succ w ih =>
    cases bits with
    | nil => rfl
    | cons b rest =>
      have short : rest.length < w := by simp only [List.length_cons] at h; omega
      simp only [consumeFairWord,ih short,Option.map_none]

/-- On a supplied sequence of complete rows, the numeric results are
exactly the corresponding big-endian fair words. -/
theorem consumeSteinerSeedWords_prefix (w : ℕ) (rows : List (Fin w → Bool)) (tail : List Bool) :
    consumeSteinerSeedWords w rows.length (rows.flatMap List.ofFn++tail) =
      some (rows.map (uniformBitsEquiv w),tail) := by
  induction rows with
  | nil => rfl
  | cons row rows ih =>
    simp only [List.length_cons,List.flatMap_cons,List.append_assoc,consumeSteinerSeedWords,consumeFairWord_ofFn,
      Option.bind_some,ih,Option.map_some,List.map_cons]

/-- Exhaustion occurs exactly when the tape is shorter than the total fixed-width prefix. -/
theorem consumeSteinerSeedWords_eq_none_iff (width count : ℕ) (bits : List Bool) :
    consumeSteinerSeedWords width count bits = none ↔ bits.length < count*width := by
  induction count generalizing bits with
  | zero => simp [consumeSteinerSeedWords]
  | succ count ih =>
    by_cases fits : width ≤ bits.length
    · obtain ⟨⟨first,tail⟩,split⟩ := seedWordsSplit width bits fits
      rw [split]
      simp only [consumeSteinerSeedWords,consumeFairWord_ofFn,Option.bind_some,Option.map_eq_none_iff,ih,
        List.length_append,List.length_ofFn,Nat.succ_mul]
      omega
    · have short := Nat.lt_of_not_ge fits
      simp only [consumeSteinerSeedWords,seedWordsWordShort short,Option.bind_none,true_iff,Nat.succ_mul]
      omega

private def seedWordsLoop (w count : ℕ) (bits : List Bool) (out : List SeedWordsSymbol) :
    let result := ((consumeSteinerSeedWords w count bits).map (fun (words,tail) =>
      out.reverse++encodeSteinerSeedWordRows w words tail)).getD []
    SeedWordsRun (seedWordsCfg (some .row) (bits.map seedWordsBit) (seedWordsMarks count) (seedWordsMarks w) [] out)
      (seedWordsCfg none result [] [] [] []) ((3*w+4)*count+3*w+out.length+8) := by
  dsimp only
  induction count generalizing bits out with
  | zero =>
    simp only [consumeSteinerSeedWords,Option.map_some,Option.getD_some,encodeSteinerSeedWordRows,List.flatMap_nil,List.nil_append]
    exact seedWordsRelax (seedWordsFinish (bits.map seedWordsBit) out w) (by omega)
  | succ count ih =>
    by_cases enough : w ≤ bits.length
    · obtain ⟨⟨word,tail⟩,split⟩ := seedWordsSplit w bits enough
      rw [split]
      let saved := seedWordsMarker::((List.ofFn word).map seedWordsBit).reverse++out
      have row := seedWordsCompleteRow count w (List.ofFn word) tail out List.length_ofFn
      have rest := ih tail saved
      have all := seedWordsThen row rest
      have len : saved.length = w+out.length+1 := by
        simp only [saved,List.length_cons,List.length_append,List.length_reverse,List.length_map,List.length_ofFn]
        omega
      have bound : 2*w+3+((3*w+4)*count+3*w+saved.length+8) ≤ (3*w+4)*(count+1)+3*w+out.length+8 := by
        rw [len,Nat.mul_succ]
        omega
      have run := seedWordsRelax all bound
      simp only [consumeSteinerSeedWords,consumeFairWord_ofFn,Option.bind_some]
      cases more : consumeSteinerSeedWords w count tail with
      | none => simpa only [more,Option.map_none,Option.getD_none] using run
      | some result =>
        rcases result with ⟨words,suffix⟩
        simpa only [more,Option.map_some,Option.getD_some,saved,encodeSteinerSeedWordRows,List.flatMap_cons,
          Equiv.symm_apply_apply,List.reverse_cons,List.reverse_append,List.reverse_reverse,List.append_assoc,
          List.singleton_append,List.cons_append] using run
    · have short := Nat.lt_of_not_ge enough
      simp only [consumeSteinerSeedWords,seedWordsWordShort short,Option.bind_none,Option.map_none,Option.getD_none]
      have counter : count ≤ (3*w+4)*count := by
        simpa only [Nat.one_mul] using Nat.mul_le_mul_right count (show 1 ≤ 3*w+4 by omega)
      exact seedWordsRelax (seedWordsIncompleteRow count w bits out short) (by rw [Nat.mul_succ]; omega)

private theorem seedWordsInit (input : List SeedWordsSymbol) :
    initList steinerFixedSeedWordsMachine input = seedWordsCfg (some .count) input [] [] [] [] := by
  apply congrArg (fun stk : Fin 5 → List SeedWordsSymbol =>
    (⟨some .count,none,stk⟩ : steinerFixedSeedWordsMachine.Cfg))
  funext i
  fin_cases i <;> rfl

private theorem seedWordsHalt (output : List SeedWordsSymbol) :
    haltList steinerFixedSeedWordsMachine output = seedWordsCfg none output [] [] [] [] := by
  apply congrArg (fun stk : Fin 5 → List SeedWordsSymbol => (⟨none,none,stk⟩ : steinerFixedSeedWordsMachine.Cfg))
  funext i
  fin_cases i <;> rfl

/-- The machine agrees with repeated fair-word reads on the supplied
tape, including early exhaustion. -/
def steinerFixedSeedWordsMachine_run (request : ℕ × ℕ × List Bool) :
    TM2OutputsInTime steinerFixedSeedWordsMachine (encodeSteinerFixedSeedWords request)
      (some (steinerFixedSeedWordsAnswer request)) ((3*request.2.1+5)*request.1+4*request.2.1+10) := by
  obtain ⟨count,width,bits⟩ := request
  have countRun := seedWordsLoadCount count (seedWordsMarks width++seedWordsHeaderEnd::bits.map seedWordsBit)
  have widthRun := seedWordsLoadWidth count width (bits.map seedWordsBit)
  have read := seedWordsLoop width count bits []
  simp only [List.reverse_nil,List.nil_append,List.length_nil,Nat.add_zero] at read
  change SeedWordsRun (initList steinerFixedSeedWordsMachine (encodeSteinerFixedSeedWords (count,width,bits)))
    (haltList steinerFixedSeedWordsMachine (steinerFixedSeedWordsAnswer (count,width,bits))) _
  rw [seedWordsInit,seedWordsHalt]
  refine seedWordsRelax (seedWordsThen (seedWordsThen countRun widthRun) read) ?_
  change count+1+(width+1)+((3*width+4)*count+3*width+8) ≤ (3*width+5)*count+4*width+10
  rw [show 3*width+5 = (3*width+4)+1 by omega]
  simp only [Nat.add_mul,Nat.one_mul]
  omega

/-- The fixed-width decoder is polynomial in the framed unary counts
and the supplied tape length. -/
noncomputable def steinerFixedSeedWordsMachine_polytime :
    TM2ComputableInPolyTime encodeSteinerFixedSeedWords id steinerFixedSeedWordsAnswer where
  tm := steinerFixedSeedWordsMachine
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time := Polynomial.C 3*Polynomial.X^2+Polynomial.C 5*Polynomial.X+Polynomial.C 10
  outputsFun request := by
    obtain ⟨count,width,bits⟩ := request
    let X := (encodeSteinerFixedSeedWords (count,width,bits)).length
    have length : X = count+width+bits.length+2 := by
      simp only [X,encodeSteinerFixedSeedWords,seedWordsMarks,List.length_append,List.length_replicate,
        List.length_cons,List.length_map]
      omega
    have product : width*count ≤ X^2 := by
      rw [pow_two]
      exact Nat.mul_le_mul (by omega) (by omega)
    have bound : (3*width+5)*count+4*width+10 ≤ 3*X^2+5*X+10 := by
      rw [Nat.add_mul,Nat.mul_assoc]
      omega
    simpa only [Equiv.refl,List.map_id_fun,id_eq,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,
      Polynomial.eval_C,Polynomial.eval_X] using
      (show TM2OutputsInTime steinerFixedSeedWordsMachine (encodeSteinerFixedSeedWords (count,width,bits))
        (some (steinerFixedSeedWordsAnswer (count,width,bits))) (3*X^2+5*X+10) from
        seedWordsRelax (steinerFixedSeedWordsMachine_run (count,width,bits)) bound)

end OnlineReachabilityPreservers
