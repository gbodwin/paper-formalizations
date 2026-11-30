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
open BinaryArrayBatch (runWithChildWork runWithChildWork_value runWithChildWork_paid childBudget_le childCeiling)
open ShortcutInteriorReach (Reach)

structure Storage where
  State : Type
  pack : ∀ {m : ℕ}, PairFlags m → State × ℕ
  read : ∀ {m : ℕ}, State → Fin m → Fin m → Bool × ℕ

def Storage.Sound (storage : Storage) : Prop :=
  ∀ {m : ℕ} (table : PairFlags m) (s t : Fin m), (storage.read (storage.pack table).1 s t).1=table[s.val][t.val]

def Storage.Paid (storage : Storage) (packCap readCap : ℕ → ℕ) : Prop :=
  (∀ {m : ℕ} (table : PairFlags m), (storage.pack table).2 ≤ packCap m) ∧
  (∀ {m : ℕ} (table : PairFlags m) (s t : Fin m), (storage.read (storage.pack table).1 s t).2 ≤ readCap m)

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

private def admit (storage : Storage) {m : ℕ} (stored : storage.State) (p s t : Fin m) : Bool × ℕ :=
  let direct := storage.read stored s t
  if direct.1 then (true,direct.2+4)
  else
    let incoming := storage.read stored s p
    if incoming.1 then
      let outgoing := storage.read stored p t
      (outgoing.1,direct.2+incoming.2+outgoing.2+8)
    else (false,direct.2+incoming.2+8)

private theorem admit_value (storage : Storage) (sound : storage.Sound) {m : ℕ}
    (table : PairFlags m) (p s t : Fin m) :
    (admit storage (storage.pack table).1 p s t).1 =
      (table[s.val][t.val] || (table[s.val][p.val] && table[p.val][t.val])) := by
  unfold Storage.Sound at sound
  simp only [admit,sound]
  cases table[s.val][t.val] <;> cases table[s.val][p.val] <;> simp

private theorem admit_paid (storage : Storage) {m bound : ℕ} (table : PairFlags m)
    (paid : ∀ s t : Fin m, (storage.read (storage.pack table).1 s t).2 ≤ bound) (p s t : Fin m) :
    (admit storage (storage.pack table).1 p s t).2 ≤ 3*bound+8 := by
  have direct := paid s t
  have incoming := paid s p
  have outgoing := paid p t
  unfold admit
  dsimp only
  split
  · omega
  · split <;> dsimp only <;> omega

private def step (storage : Storage) {m : ℕ} (table : PairFlags m) (p : Fin m) : PairFlags m × ℕ :=
  let packed := storage.pack table
  let updated := fill (admit storage packed.1 p)
  (updated.1,packed.2+updated.2+4)

private def stepBudget {R : Type*} [Semiring R] (m packCost readCost : R) : R :=
  packCost+fillBudget m (3*readCost+8)+4

private theorem step_paid (storage : Storage) {packCap readCap : ℕ → ℕ} (paid : storage.Paid packCap readCap)
    {m : ℕ} (table : PairFlags m) (p : Fin m) :
    (step storage table p).2 ≤ stepBudget m (packCap m) (readCap m) := by
  exact Nat.add_le_add_right (Nat.add_le_add (paid.1 table)
    (fill_paid _ (admit_paid storage table (paid.2 table) p))) 4

private def Correct {m : ℕ} (D : Input m) (S : Finset (Fin m)) (table : PairFlags m) : Prop :=
  ∀ s t : Fin m, table[s.val][t.val]=true ↔ Reach D.graph S s t

private theorem step_correct (storage : Storage) (sound : storage.Sound)
    {m : ℕ} (D : Input m) (S : Finset (Fin m)) (table : PairFlags m)
    (correct : Correct D S table) (p : Fin m) : Correct D (insert p S) (step storage table p).1 := by
  intro s t
  simp only [step,fill_cell,admit_value storage sound,Bool.or_eq_true,Bool.and_eq_true,correct s t,correct s p,correct p t,
    ShortcutInteriorReach.insert_iff]

abbrev FlagReader (m : ℕ) := Fin m → Bool × ℕ

private def scan (storage : Storage) {m : ℕ} (flags : FlagReader m) (table : PairFlags m) : List (Fin m) → PairFlags m × ℕ
  | [] => (table,4)
  | p::tail =>
    let flag := flags p
    let updated := if flag.1 then step storage table p else (table,0)
    let result := scan storage flags updated.1 tail
    (result.1,flag.2+updated.2+result.2+6)

private def passBudget {R : Type*} [Semiring R] (m packCost readCost flagCost : R) : R :=
  flagCost+stepBudget m packCost readCost+6

private theorem scan_paid (storage : Storage) {packCap readCap : ℕ → ℕ} (paid : storage.Paid packCap readCap)
    {m flagCap : ℕ} (flags : FlagReader m) (flagPaid : ∀ p, (flags p).2 ≤ flagCap)
    (table : PairFlags m) (pivots : List (Fin m)) :
    (scan storage flags table pivots).2 ≤ pivots.length*passBudget m (packCap m) (readCap m) flagCap+4 := by
  induction pivots generalizing table with
  | nil => simp only [scan,List.length_nil,zero_mul,zero_add,le_refl]
  | cons p tail ih =>
    let flag := flags p
    let updated := if flag.1 then step storage table p else (table,0)
    have test : flag.2 ≤ flagCap := flagPaid p
    have advance : updated.2 ≤ stepBudget m (packCap m) (readCap m) := by
      unfold updated
      split
      · exact step_paid storage paid table p
      · exact Nat.zero_le _
    have rest := ih updated.1
    change flag.2+updated.2+(scan storage flags updated.1 tail).2+6 ≤ _
    simp only [List.length_cons,Nat.add_mul,Nat.one_mul]
    unfold passBudget at rest ⊢
    omega

private theorem scan_correct (storage : Storage) (sound : storage.Sound)
    {m : ℕ} (D : Input m) (flags : FlagReader m) (readFlags : ∀ p : Fin m, (flags p).1=D.removed[p.val])
    (table : PairFlags m) (pivots : List (Fin m))
    (S : Finset (Fin m)) (correct : Correct D S table) :
    Correct D (S ∪ pivots.toFinset.filter (fun v => D.removed[v.val]=true)) (scan storage flags table pivots).1 := by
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
      simpa only [scan,readFlags,allowed,ite_true] using
        ih (step storage table p).1 (insert p S) (step_correct storage sound D S table correct p)
    · have same : S ∪ (p::tail).toFinset.filter (fun v => D.removed[v.val]=true)=
          S ∪ tail.toFinset.filter (fun v => D.removed[v.val]=true) := by
        ext v
        by_cases pivot : v=p
        · subst v; simp [allowed]
        · simp [pivot]
      rw [same]
      simpa only [scan,readFlags,allowed,Bool.false_eq_true,ite_false] using ih table S correct

private def offDiagonal (storage : Storage) {m : ℕ} (stored : storage.State) (s t : Fin m) : Bool × ℕ :=
  let equal := BinaryEdgeGadget.equalNatural s.val t.val
  if equal.1 then (false,equal.2+4)
  else
    let found := storage.read stored s t
    (found.1,equal.2+found.2+4)

private theorem offDiagonal_true (storage : Storage) (sound : storage.Sound)
    {m : ℕ} (table : PairFlags m) (s t : Fin m) :
    (offDiagonal storage (storage.pack table).1 s t).1=true ↔ s≠t ∧ table[s.val][t.val]=true := by
  by_cases same : s=t
  · subst t
    simp [offDiagonal,(BinaryEdgeGadget.equalNatural_value _ _).mpr rfl]
  · have distinct : ¬(BinaryEdgeGadget.equalNatural s.val t.val).1=true :=
      fun h => same (Fin.ext ((BinaryEdgeGadget.equalNatural_value _ _).mp h))
    simp [offDiagonal,distinct,sound table s t,same]

private theorem offDiagonal_paid (storage : Storage) {m bound : ℕ} (table : PairFlags m)
    (s t : Fin m) (actual : (storage.read (storage.pack table).1 s t).2 ≤ bound) :
    (offDiagonal storage (storage.pack table).1 s t).2 ≤ 64*(m+1)^2+bound+4 := by
  have equal := BinaryEdgeGadget.equalNatural_paid s.isLt.le t.isLt.le
  unfold offDiagonal
  dsimp only
  split <;> dsimp only <;> omega

def runUsingFlags (storage : Storage) {m : ℕ} (D : Input m) (flags : FlagReader m) : PairFlags m × ℕ :=
  let scanned := scan storage flags D.adjacency (List.finRange m)
  let packed := storage.pack scanned.1
  let result := fill (offDiagonal storage packed.1)
  (result.1,scanned.2+packed.2+result.2+4)

theorem runUsingFlags_storage_eq (prior retained : Storage) {m : ℕ} (D : Input m) (flags : FlagReader m)
    (fees : ∀ table : PairFlags m, (retained.pack table).2=(prior.pack table).2)
    (reads : ∀ (table : PairFlags m) (s t : Fin m),
      retained.read (retained.pack table).1 s t=prior.read (prior.pack table).1 s t) :
    runUsingFlags retained D flags=runUsingFlags prior D flags := by
  have sameStep (table : PairFlags m) (pivot : Fin m) :
      step retained table pivot=step prior table pivot := by
    have cells : admit retained (retained.pack table).1 pivot=admit prior (prior.pack table).1 pivot := by
      funext s t
      simp only [admit,reads]
    simp only [step,cells,fees]
  have sameScan (table : PairFlags m) (pivots : List (Fin m)) :
      scan retained flags table pivots=scan prior flags table pivots := by
    induction pivots generalizing table with
    | nil => rfl
    | cons p rest ih => simp only [scan,sameStep,ih]
  have finalCells (table : PairFlags m) :
      offDiagonal retained (m := m) (retained.pack table).1=offDiagonal prior (m := m) (prior.pack table).1 := by
    funext s t
    simp only [offDiagonal,reads]
  simp only [runUsingFlags,sameScan,finalCells,fees]

def budgetWithFlags {R : Type*} [Semiring R] (m packCost readCost flagCost : R) : R :=
  m*passBudget m packCost readCost flagCost+4+packCost+fillBudget m (64*(m+1)^2+readCost+4)+4

theorem runUsingFlags_paid (storage : Storage) {packCap readCap : ℕ → ℕ} (paid : storage.Paid packCap readCap)
    {m flagCap : ℕ} (D : Input m) (flags : FlagReader m) (flagPaid : ∀ p, (flags p).2 ≤ flagCap) :
    (runUsingFlags storage D flags).2 ≤ budgetWithFlags m (packCap m) (readCap m) flagCap := by
  let scanned := scan storage flags D.adjacency (List.finRange m)
  have loop : scanned.2 ≤ m*passBudget m (packCap m) (readCap m) flagCap+4 := by
    simpa only [List.length_finRange] using scan_paid storage paid flags flagPaid D.adjacency (List.finRange m)
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add loop (paid.1 scanned.1))
    (fill_paid _ (fun s t => offDiagonal_paid storage scanned.1 s t (paid.2 scanned.1 s t)))) 4

private theorem runUsingFlags_cell (storage : Storage) (sound : storage.Sound) {m : ℕ}
    (D : Input m) (flags : FlagReader m) (readFlags : ∀ p : Fin m, (flags p).1=D.removed[p.val]) (s t : Fin m) :
    (runUsingFlags storage D flags).1[s.val][t.val]=D.materialize.adjacency[s.val][t.val] := by
  let scanned := scan storage flags D.adjacency (List.finRange m)
  have start : Correct D ∅ D.adjacency := by
    intro s t
    change D.graph.Adj s t ↔ _
    exact ShortcutInteriorReach.empty_iff.symm
  have allowed : (∅ : Finset (Fin m)) ∪ (List.finRange m).toFinset.filter (fun v => D.removed[v.val]=true)=D.removedSet := by
    ext v
    simp
  have closed : Correct D D.removedSet scanned.1 :=
    allowed ▸ scan_correct storage sound D flags readFlags D.adjacency (List.finRange m) ∅ start
  apply Bool.eq_iff_iff.mpr
  rw [Input.materialize_cell,Input.shortcut_true]
  change (fill (offDiagonal storage (storage.pack scanned.1).1)).1[s.val][t.val]=true ↔ _
  rw [fill_cell,offDiagonal_true storage sound,closed s t]
  exact and_congr_right ShortcutInteriorReach.restricted_iff

theorem runUsingFlags_value (storage : Storage) (sound : storage.Sound) {m : ℕ}
    (D : Input m) (flags : FlagReader m) (readFlags : ∀ p : Fin m, (flags p).1=D.removed[p.val]) :
    (runUsingFlags storage D flags).1=D.materialize.adjacency := by
  apply Vector.ext
  intro i hi
  apply Vector.ext
  intro j hj
  exact runUsingFlags_cell storage sound D flags readFlags ⟨i,hi⟩ ⟨j,hj⟩

theorem budgetWithFlags_mono {m n p q r s a b : ℕ} (size : m ≤ n) (pack : p ≤ q) (read : r ≤ s) (flags : a ≤ b) :
    budgetWithFlags m p r a ≤ budgetWithFlags n q s b := by
  unfold budgetWithFlags passBudget stepBudget fillBudget childCeiling
  gcongr

theorem budgetWithFlags_eval (m packCost readCost flagCost : Polynomial ℕ) (x : ℕ) :
    (budgetWithFlags m packCost readCost flagCost).eval x=
      budgetWithFlags (m.eval x) (packCost.eval x) (readCost.eval x) (flagCost.eval x) := by
  simp only [budgetWithFlags,passBudget,stepBudget,fillBudget,childCeiling,
    eval_add,eval_mul,eval_pow,eval_ofNat,eval_one,eval_zero]

def runUsing (storage : Storage) {m : ℕ} (D : Input m) : PairFlags m × ℕ :=
  runUsingFlags storage D (BinaryVectorAccess.read D.removed)

def budgetWithStorage {R : Type*} [Semiring R] (m packCost readCost : R) : R :=
  budgetWithFlags m packCost readCost (BinaryVectorAccess.budget m)

theorem runUsing_paid (storage : Storage) {packCap readCap : ℕ → ℕ} (paid : storage.Paid packCap readCap)
    {m : ℕ} (D : Input m) : (runUsing storage D).2 ≤ budgetWithStorage m (packCap m) (readCap m) :=
  runUsingFlags_paid storage paid D (BinaryVectorAccess.read D.removed)
    (fun p => BinaryVectorAccess.read_paid D.removed p (Nat.size_le.mpr Nat.lt_two_pow_self))

theorem runUsing_value (storage : Storage) (sound : storage.Sound) {m : ℕ} (D : Input m) :
    (runUsing storage D).1=D.materialize.adjacency :=
  runUsingFlags_value storage sound D (BinaryVectorAccess.read D.removed) (BinaryVectorAccess.read_value D.removed)

theorem budgetWithStorage_mono {m n p q r s : ℕ} (size : m ≤ n) (pack : p ≤ q) (read : r ≤ s) :
    budgetWithStorage m p r ≤ budgetWithStorage n q s := by
  apply budgetWithFlags_mono size pack read
  unfold BinaryVectorAccess.budget
  gcongr

theorem budgetWithStorage_eval (m packCost readCost : Polynomial ℕ) (x : ℕ) :
    (budgetWithStorage m packCost readCost).eval x=
      budgetWithStorage (m.eval x) (packCost.eval x) (readCost.eval x) := by
  simp only [budgetWithStorage,budgetWithFlags_eval,BinaryVectorAccess.budget,eval_add,eval_mul,eval_pow,
    eval_ofNat,eval_one]

private def typed : Storage :=
  ⟨EncodedSequenceAccess.Value,ClosedBooleanMatrix.encode,ClosedBooleanMatrix.read⟩

private theorem typed_sound : typed.Sound := fun table s t => ClosedBooleanMatrix.read_value table s t

def run {m : ℕ} (D : Input m) : PairFlags m × ℕ := runUsing typed D

def budget {R : Type*} [Semiring R] (m : R) : R :=
  budgetWithStorage m (ClosedBooleanMatrix.encodeBudget m) (ClosedBooleanMatrix.readBudget m)

theorem run_paid {m : ℕ} (D : Input m) : (run D).2 ≤ budget m :=
  runUsing_paid typed ⟨fun table => ClosedBooleanMatrix.encode_paid table,fun table s t =>
    ClosedBooleanMatrix.read_paid table s t⟩ D

theorem run_cell {m : ℕ} (D : Input m) (s t : Fin m) :
    (run D).1[s.val][t.val]=D.materialize.adjacency[s.val][t.val] :=
  runUsingFlags_cell typed typed_sound D (BinaryVectorAccess.read D.removed)
    (BinaryVectorAccess.read_value D.removed) s t

theorem run_value {m : ℕ} (D : Input m) : (run D).1=D.materialize.adjacency :=
  runUsing_value typed typed_sound D

theorem budget_mono {m n : ℕ} (size : m ≤ n) : budget m ≤ budget n := by
  apply budgetWithStorage_mono size
  · unfold ClosedBooleanMatrix.encodeBudget
    gcongr
  · unfold ClosedBooleanMatrix.readBudget
    gcongr

theorem budget_eval (m : Polynomial ℕ) (x : ℕ) : (budget m).eval x=budget (m.eval x) := by
  simp only [budget,budgetWithStorage_eval,ClosedBooleanMatrix.encodeBudget_eval,ClosedBooleanMatrix.readBudget_eval]

end DirectedFlowCutGap.ClosedShortcutMatrix
