import DirectedFlowCutGap.DirectDemandWire
import DirectedFlowCutGap.CheckedCompactionLayout
import DirectedFlowCutGap.AddressedClosedBooleanMatrix

/-! Measure label comparisons and indexed table construction in the direct
demand branch. The two resulting masks have the same directed arcs as the
unmetered deletion test. -/
namespace DirectedFlowCutGap.MeasuredDirectDemandMask

open BinaryArrayBatch (runWithChildWork runWithChildWork_value runWithChildWork_paid childCeiling childBudget_le)
open BinaryFractionalWalkOracle (Adjacency graph adjacent)
open CheckedCompactionLayout (lessNatural lessNatural_value lessNatural_work comparisonWork)
open RationalExactEdgeOracle (Edge arcSet_value)
open RetainedGridState (flag PairFlags)

def labelEq {n : Nat} (s t : Fin n) : Bool × Nat :=
  let forward := lessNatural s.val t.val
  let backward := lessNatural t.val s.val
  (!(forward.1 || backward.1),forward.2+backward.2+4)

theorem labelEq_value {n : Nat} (s t : Fin n) :
    (labelEq s t).1 = decide (s = t) := by
  apply Bool.eq_iff_iff.mpr
  simp [labelEq,lessNatural_value,Fin.ext_iff]
  omega

def comparisonCap {R : Type*} [Semiring R] (n : R) : R := 2*(32*(n+1)^2+16*(n+1))+4

theorem labelEq_paid {n : Nat} (s t : Fin n) : (labelEq s t).2 ≤ comparisonCap n := by
  have width : n.size ≤ n := Nat.size_le.mpr n.lt_two_pow_self
  have widen : comparisonWork n.size ≤ 32*(n+1)^2+16*(n+1) := by
    unfold comparisonWork
    gcongr
  have forward := (lessNatural_work s.isLt.le t.isLt.le).trans widen
  have backward := (lessNatural_work t.isLt.le s.isLt.le).trans widen
  unfold comparisonCap labelEq
  dsimp only
  omega

private def findDemand {n : Nat} (e : Edge n) : List (Edge n) → Bool × Nat
  | [] => (false,1)
  | f::rest =>
    let s := labelEq e.1 f.1
    let t := labelEq e.2 f.2
    if s.1 && t.1 then (true,s.2+t.2+4)
    else let found := findDemand e rest
         (found.1,s.2+t.2+found.2+4)

private theorem findDemand_value {n : Nat} (e : Edge n) (D : List (Edge n)) :
    (findDemand e D).1 = decide (e ∈ D) := by
  induction D with
  | nil => rfl
  | cons f rest ih =>
    by_cases same : e = f
    · subst f
      simp [findDemand,labelEq_value]
    · have can't : ¬(e.1 = f.1 ∧ e.2 = f.2) :=
        fun both => same (Prod.ext both.1 both.2)
      simp [findDemand,labelEq_value,same,can't,ih]

private theorem findDemand_paid {n : Nat} (e : Edge n) (D : List (Edge n)) :
    (findDemand e D).2 ≤ D.length*(2*comparisonCap n+4)+1 := by
  induction D with
  | nil => simp [findDemand]
  | cons f rest ih =>
    have first := labelEq_paid e.1 f.1
    have last := labelEq_paid e.2 f.2
    unfold findDemand
    dsimp only
    simp only [List.length_cons,Nat.add_mul,Nat.one_mul]
    split <;> omega

private def tested {n : Nat} (present : Bool × Nat) (D : List (Edge n)) (s t : Fin n) : Bool × Nat :=
  let distinct := labelEq s t
  let demanded := findDemand (s,t) D
  (present.1 && !distinct.1 && demanded.1,present.2+distinct.2+demanded.2+6)

private def cell {n : Nat} (A : Adjacency n) (D : List (Edge n)) (s t : Fin n) : Bool × Nat :=
  tested (adjacent A s t) D s t

private theorem cell_value {n : Nat} (A : Adjacency n) (D : List (Edge n)) (s t : Fin n) :
    (cell A D s t).1 = true ↔ (graph A).Adj s t ∧ (s,t) ∈ D ∧ s ≠ t := by
  simp [cell,tested,labelEq_value,findDemand_value,and_assoc,and_left_comm,and_comm]

private theorem cell_paid {n : Nat} (A : Adjacency n) (D : List (Edge n)) (s t : Fin n) :
    (cell A D s t).2 ≤ D.length*(2*comparisonCap n+4)+comparisonCap n+25 := by
  have compare := labelEq_paid s t
  have scan := findDemand_paid (s,t) D
  simp only [cell,tested,adjacent,EncodedArrayStorage.readCallback]
  omega

def table {n : Nat} (read : Fin n → Fin n → Bool × Nat) : PairFlags n × Nat :=
  let rows := runWithChildWork fun s =>
    let row := runWithChildWork fun t =>
      let observed := read s t
      ((observed.1,0),observed.2)
    ((row.1.1,0),row.2)
  (rows.1.1,rows.2)

theorem table_cell {n : Nat} (read : Fin n → Fin n → Bool × Nat) (s t : Fin n) :
    (table read).1[s.val][t.val] = (read s t).1 := by
  simp only [table,runWithChildWork_value,Vector.getElem_ofFn]

def tableBudget {R : Type*} [Semiring R] (n cell : R) : R :=
  childCeiling n 0 (childCeiling n 0 cell)

theorem table_paid {n cap : Nat} (read : Fin n → Fin n → Bool × Nat)
    (fit : ∀ s t, (read s t).2 ≤ cap) : (table read).2 ≤ tableBudget n cap := by
  let fillRow (s : Fin n) := runWithChildWork fun t => (((read s t).1,0),(read s t).2)
  have row (s : Fin n) : (fillRow s).2 ≤ childCeiling n 0 cap :=
    (runWithChildWork_paid (cap := 0) (childCap := cap) _ (fun _ => le_rfl) (fit s)).trans
      (childBudget_le n 0 cap)
  let fillCell (s : Fin n) := (((fillRow s).1.1,0),(fillRow s).2)
  exact (runWithChildWork_paid (cap := 0) (childCap := childCeiling n 0 cap)
    fillCell (fun _ => le_rfl) row).trans (childBudget_le n 0 _)

def forced {n : Nat} (A : Adjacency n) (D : List (Edge n)) : PairFlags n × Nat :=
  table (cell A D)

theorem forced_value {n : Nat} (A : Adjacency n) (D : List (Edge n)) :
    (forced A D).1 = DirectDemandWire.mask (DirectDemandCut.forced A D) := by
  apply Vector.ext
  intro i h₁
  apply Vector.ext
  intro j h₃
  let s : Fin n := ⟨i,h₁⟩
  let t : Fin n := ⟨j,h₃⟩
  change (table (cell A D)).1[s.val][t.val] = _
  rw [table_cell]
  apply Bool.eq_iff_iff.mpr
  simpa only [DirectDemandWire.mask,Vector.getElem_ofFn,decide_eq_true_eq,
    DirectDemandCut.forced,Finset.mem_filter,arcSet_value,mem_graphEdges] using cell_value A D s t

def forcedBudget {R : Type*} [Semiring R] (vertices demands : R) : R :=
  tableBudget vertices (demands*(2*comparisonCap vertices+4)+comparisonCap vertices+25)

theorem forced_paid {n : Nat} (A : Adjacency n) (D : List (Edge n)) :
    (forced A D).2 ≤ forcedBudget n D.length := table_paid _ (cell_paid A D)

def packed {n : Nat} (A : Adjacency n) (D : List (Edge n)) : PairFlags n × Nat :=
  let adjacency := AddressedClosedBooleanMatrix.pack A []
  let mask := table (fun s t => tested (AddressedClosedBooleanMatrix.read adjacency.1 s t) D s t)
  (mask.1,adjacency.2+mask.2+4)

theorem packed_value {n : Nat} (A : Adjacency n) (D : List (Edge n)) :
    (packed A D).1 = (forced A D).1 := by
  apply Vector.ext
  intro i hi
  apply Vector.ext
  intro j hj
  let s : Fin n := ⟨i,hi⟩
  let t : Fin n := ⟨j,hj⟩
  change _[s.val][t.val] = _
  unfold packed forced
  dsimp only
  rw [table_cell,table_cell _ s t]
  simp only [tested,cell,AddressedClosedBooleanMatrix.read_value,adjacent,EncodedArrayStorage.readCallback]

def packedBudget {R : Type*} [Semiring R] (n d : R) : R :=
  AddressedClosedBooleanMatrix.packBudget n+
    tableBudget n (d*(2*comparisonCap n+4)+comparisonCap n+AddressedClosedBooleanMatrix.readBudget n+7)+4

theorem packed_paid {n : Nat} (A : Adjacency n) (D : List (Edge n)) :
    (packed A D).2 ≤ packedBudget n D.length := by
  have pack := AddressedClosedBooleanMatrix.pack_paid A []
  have callback (s t : Fin n) :
      (tested (AddressedClosedBooleanMatrix.read (AddressedClosedBooleanMatrix.pack A []).1 s t) D s t).2 ≤
        D.length*(2*comparisonCap n+4)+comparisonCap n+AddressedClosedBooleanMatrix.readBudget n+7 := by
    have eq := labelEq_paid s t
    have search := findDemand_paid (s,t) D
    have lookup := AddressedClosedBooleanMatrix.read_paid A [] s t
    unfold tested
    dsimp only
    omega
  have traversed := table_paid _ callback
  unfold packed packedBudget
  dsimp only
  omega

end DirectedFlowCutGap.MeasuredDirectDemandMask
