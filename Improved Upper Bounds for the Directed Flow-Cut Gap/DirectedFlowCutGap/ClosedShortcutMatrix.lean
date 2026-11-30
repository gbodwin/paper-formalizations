import DirectedFlowCutGap.ShortcutInteriorReach
import DirectedFlowCutGap.EncodedShortcutReachability
import DirectedFlowCutGap.ClosedBooleanMatrix
import DirectedFlowCutGap.BinaryEdgeGadget
import DirectedFlowCutGap.BinaryArrayBatch

/-! Admit each removed vertex once and update all Boolean shortcuts together.
Every phase reads the immutable matrix of the preceding phase. -/
namespace DirectedFlowCutGap.ClosedShortcutMatrix

open Polynomial
open EncodedShortcutReachability (Input)
open RetainedGridState (PairFlags)
open EncodedSequenceAccess (Value)
open ClosedBooleanMatrix (read)
open BinaryArrayBatch (runWithChildWork runWithChildWork_value runWithChildWork_paid childBudget_le childCeiling)
open ShortcutInteriorReach (Reach)

private def fillRow {m : ℕ} (f : Fin m → Fin m → Bool × ℕ) (s : Fin m) :
    (Vector Bool m × ℕ) × ℕ :=
  runWithChildWork fun t => let cell := f s t; ((cell.1,0),cell.2)

private def fill {m : ℕ} (f : Fin m → Fin m → Bool × ℕ) : PairFlags m × ℕ :=
  let rows := runWithChildWork fun s => let row := fillRow f s; ((row.1.1,0),row.2)
  (rows.1.1,rows.2)

private theorem fill_cell {m : ℕ} (f : Fin m → Fin m → Bool × ℕ) (s t : Fin m) :
    (fill f).1[s.val][t.val]=(f s t).1 := by
  simp only [fill,fillRow,runWithChildWork_value,Vector.getElem_ofFn]

private def fillBudget {R : Type*} [Semiring R] (m B : R) : R :=
  childCeiling m 0 (childCeiling m 0 B)

private theorem fill_paid {m B : ℕ} (f : Fin m → Fin m → Bool × ℕ)
    (paid : ∀ s t, (f s t).2 ≤ B) : (fill f).2 ≤ fillBudget m B := by
  have row (s : Fin m) : (fillRow f s).2 ≤ childCeiling m 0 B :=
    (runWithChildWork_paid _ (fun _ => le_refl 0) (paid s)).trans (childBudget_le _ _ _)
  let makeRow (s : Fin m) : (Vector Bool m × ℕ) × ℕ :=
    let result := fillRow f s
    ((result.1.1,0),result.2)
  exact (runWithChildWork_paid makeRow (fun _ => le_refl 0) row).trans (childBudget_le _ _ _)

private def admit {m : ℕ} (stored : Value) (p s t : Fin m) : Bool × ℕ :=
  let direct := read stored s t
  if direct.1 then (true,direct.2+4)
  else
    let incoming := read stored s p
    if incoming.1 then
      let outgoing := read stored p t
      (outgoing.1,direct.2+incoming.2+outgoing.2+8)
    else (false,direct.2+incoming.2+8)

private theorem admit_value {m : ℕ} (table : PairFlags m) (p s t : Fin m) :
    (admit (ClosedBooleanMatrix.encode table).1 p s t).1 =
      (table[s.val][t.val] || (table[s.val][p.val] && table[p.val][t.val])) := by
  simp only [admit,ClosedBooleanMatrix.read_value]
  cases table[s.val][t.val] <;> cases table[s.val][p.val] <;> simp

private theorem admit_paid {m : ℕ} (table : PairFlags m) (p s t : Fin m) :
    (admit (ClosedBooleanMatrix.encode table).1 p s t).2 ≤ 3*ClosedBooleanMatrix.readBudget m+8 := by
  have direct := ClosedBooleanMatrix.read_paid table s t
  have incoming := ClosedBooleanMatrix.read_paid table s p
  have outgoing := ClosedBooleanMatrix.read_paid table p t
  unfold admit
  dsimp only
  split
  · omega
  · split <;> dsimp only <;> omega

private def step {m : ℕ} (table : PairFlags m) (p : Fin m) : PairFlags m × ℕ :=
  let packed := ClosedBooleanMatrix.encode table
  let updated := fill (admit packed.1 p)
  (updated.1,packed.2+updated.2+4)

private def stepBudget {R : Type*} [Semiring R] (m : R) : R :=
  ClosedBooleanMatrix.encodeBudget m+fillBudget m (3*ClosedBooleanMatrix.readBudget m+8)+4

private theorem step_paid {m : ℕ} (table : PairFlags m) (p : Fin m) : (step table p).2 ≤ stepBudget m := by
  exact Nat.add_le_add_right (Nat.add_le_add (ClosedBooleanMatrix.encode_paid table)
    (fill_paid _ (admit_paid table p))) 4

private def Correct {m : ℕ} (D : Input m) (S : Finset (Fin m)) (table : PairFlags m) : Prop :=
  ∀ s t : Fin m, table[s.val][t.val]=true ↔ Reach D.graph S s t

private theorem step_correct {m : ℕ} (D : Input m) (S : Finset (Fin m)) (table : PairFlags m)
    (correct : Correct D S table) (p : Fin m) : Correct D (insert p S) (step table p).1 := by
  intro s t
  simp only [step,fill_cell,admit_value,Bool.or_eq_true,Bool.and_eq_true,correct s t,correct s p,correct p t,
    ShortcutInteriorReach.insert_iff]

private def scan {m : ℕ} (D : Input m) (table : PairFlags m) : List (Fin m) → PairFlags m × ℕ
  | [] => (table,4)
  | p::tail =>
    let flag := BinaryVectorAccess.read D.removed p
    let updated := if flag.1 then step table p else (table,0)
    let result := scan D updated.1 tail
    (result.1,flag.2+updated.2+result.2+6)

private def passBudget {R : Type*} [Semiring R] (m : R) : R :=
  BinaryVectorAccess.budget m+stepBudget m+6

private theorem scan_paid {m : ℕ} (D : Input m) (table : PairFlags m) (pivots : List (Fin m)) :
    (scan D table pivots).2 ≤ pivots.length*passBudget m+4 := by
  induction pivots generalizing table with
  | nil => simp only [scan,List.length_nil,zero_mul,zero_add,le_refl]
  | cons p tail ih =>
    let flag := BinaryVectorAccess.read D.removed p
    let updated := if flag.1 then step table p else (table,0)
    have test : flag.2 ≤ BinaryVectorAccess.budget m :=
      BinaryVectorAccess.read_paid D.removed p (Nat.size_le.mpr Nat.lt_two_pow_self)
    have advance : updated.2 ≤ stepBudget m := by
      unfold updated
      split
      · exact step_paid table p
      · exact Nat.zero_le _
    have rest := ih updated.1
    change flag.2+updated.2+(scan D updated.1 tail).2+6 ≤ _
    simp only [List.length_cons,Nat.add_mul,Nat.one_mul]
    unfold passBudget at rest ⊢
    omega

private theorem scan_correct {m : ℕ} (D : Input m) (table : PairFlags m) (pivots : List (Fin m))
    (S : Finset (Fin m)) (correct : Correct D S table) :
    Correct D (S ∪ pivots.toFinset.filter (fun v => D.removed[v.val]=true)) (scan D table pivots).1 := by
  induction pivots generalizing S table with
  | nil => simpa only [scan,List.toFinset_nil,Finset.filter_empty,Finset.union_empty] using correct
  | cons p tail ih =>
    by_cases allowed : D.removed[p.val]=true
    · have same : S ∪ (p::tail).toFinset.filter (fun v => D.removed[v.val]=true)=
          insert p S ∪ tail.toFinset.filter (fun v => D.removed[v.val]=true) := by
        ext v
        by_cases pivot : v=p
        · subst v; simp [allowed]
        · simp [pivot]
      rw [same]
      simpa only [scan,BinaryVectorAccess.read_value,allowed,ite_true] using
        ih (step table p).1 (insert p S) (step_correct D S table correct p)
    · have same : S ∪ (p::tail).toFinset.filter (fun v => D.removed[v.val]=true)=
          S ∪ tail.toFinset.filter (fun v => D.removed[v.val]=true) := by
        ext v
        by_cases pivot : v=p
        · subst v; simp [allowed]
        · simp [pivot]
      rw [same]
      simpa only [scan,BinaryVectorAccess.read_value,allowed,Bool.false_eq_true,ite_false] using ih table S correct

private def offDiagonal {m : ℕ} (stored : Value) (s t : Fin m) : Bool × ℕ :=
  let equal := BinaryEdgeGadget.equalNatural s.val t.val
  if equal.1 then (false,equal.2+4)
  else
    let found := read stored s t
    (found.1,equal.2+found.2+4)

private theorem offDiagonal_true {m : ℕ} (table : PairFlags m) (s t : Fin m) :
    (offDiagonal (ClosedBooleanMatrix.encode table).1 s t).1=true ↔ s≠t ∧ table[s.val][t.val]=true := by
  by_cases same : s=t
  · subst t
    simp [offDiagonal,(BinaryEdgeGadget.equalNatural_value _ _).mpr rfl]
  · have distinct : ¬(BinaryEdgeGadget.equalNatural s.val t.val).1=true :=
      fun h => same (Fin.ext ((BinaryEdgeGadget.equalNatural_value _ _).mp h))
    simp [offDiagonal,distinct,ClosedBooleanMatrix.read_value,same]

private theorem offDiagonal_paid {m : ℕ} (table : PairFlags m) (s t : Fin m) :
    (offDiagonal (ClosedBooleanMatrix.encode table).1 s t).2 ≤ 64*(m+1)^2+ClosedBooleanMatrix.readBudget m+4 := by
  have equal := BinaryEdgeGadget.equalNatural_paid s.isLt.le t.isLt.le
  have actual := ClosedBooleanMatrix.read_paid table s t
  unfold offDiagonal
  dsimp only
  split <;> dsimp only <;> omega

def run {m : ℕ} (D : Input m) : PairFlags m × ℕ :=
  let scanned := scan D D.adjacency (List.finRange m)
  let packed := ClosedBooleanMatrix.encode scanned.1
  let result := fill (offDiagonal packed.1)
  (result.1,scanned.2+packed.2+result.2+4)

def budget {R : Type*} [Semiring R] (m : R) : R :=
  m*passBudget m+4+ClosedBooleanMatrix.encodeBudget m+
    fillBudget m (64*(m+1)^2+ClosedBooleanMatrix.readBudget m+4)+4

theorem run_paid {m : ℕ} (D : Input m) : (run D).2 ≤ budget m := by
  let scanned := scan D D.adjacency (List.finRange m)
  have loop : scanned.2 ≤ m*passBudget m+4 := by
    simpa only [List.length_finRange] using scan_paid D D.adjacency (List.finRange m)
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add loop (ClosedBooleanMatrix.encode_paid scanned.1))
    (fill_paid _ (offDiagonal_paid scanned.1))) 4

theorem run_cell {m : ℕ} (D : Input m) (s t : Fin m) :
    (run D).1[s.val][t.val]=D.materialize.adjacency[s.val][t.val] := by
  let scanned := scan D D.adjacency (List.finRange m)
  have start : Correct D ∅ D.adjacency := by
    intro s t
    change D.graph.Adj s t ↔ _
    exact ShortcutInteriorReach.empty_iff.symm
  have allowed : (∅ : Finset (Fin m)) ∪ (List.finRange m).toFinset.filter (fun v => D.removed[v.val]=true)=D.removedSet := by
    ext v
    simp
  have closed : Correct D D.removedSet scanned.1 :=
    allowed ▸ scan_correct D D.adjacency (List.finRange m) ∅ start
  apply Bool.eq_iff_iff.mpr
  rw [Input.materialize_cell,Input.shortcut_true]
  change (fill (offDiagonal (ClosedBooleanMatrix.encode scanned.1).1)).1[s.val][t.val]=true ↔ _
  rw [fill_cell,offDiagonal_true,closed s t]
  exact and_congr_right ShortcutInteriorReach.restricted_iff

theorem run_value {m : ℕ} (D : Input m) : (run D).1=D.materialize.adjacency := by
  apply Vector.ext
  intro i hi
  apply Vector.ext
  intro j hj
  exact run_cell D ⟨i,hi⟩ ⟨j,hj⟩

theorem budget_mono {m n : ℕ} (size : m ≤ n) : budget m ≤ budget n := by
  unfold budget passBudget stepBudget fillBudget childCeiling ClosedBooleanMatrix.encodeBudget
    ClosedBooleanMatrix.readBudget BinaryVectorAccess.budget
  gcongr

theorem budget_eval (m : Polynomial ℕ) (x : ℕ) : (budget m).eval x=budget (m.eval x) := by
  simp only [budget,passBudget,stepBudget,fillBudget,childCeiling,ClosedBooleanMatrix.encodeBudget,
    ClosedBooleanMatrix.readBudget,BinaryVectorAccess.budget,eval_add,eval_mul,eval_pow,eval_ofNat,eval_one,eval_zero]

end DirectedFlowCutGap.ClosedShortcutMatrix
