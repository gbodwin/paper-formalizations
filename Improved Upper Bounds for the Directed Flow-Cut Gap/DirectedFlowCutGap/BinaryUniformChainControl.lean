import DirectedFlowCutGap.EncodedUniformChain
import DirectedFlowCutGap.BinaryEdgeGadget

/-! Construct the uniform chain with measured binary index operations.
The retained label list, adjacency and word-work record match the old builder. -/
namespace DirectedFlowCutGap.BinaryUniformChainControl

open EncodedUniformChain EncodedUnitCostReplication RawNonnegativeRational
open BinaryArrayBatch (runWithChildWork runWithChildWork_value runWithChildWork_paid childBudget_le childCeiling)
open BinaryEdgeGadget (equalNatural equalNatural_value equalNatural_paid)

private def enumerate {m : ℕ} (k : Vector ℕ m) (v : Fin m) :
    (start count : ℕ) → start+count≤k[v.val] → (List (Clone k) × ℕ) × ℕ
  | _,0,_ => (([],1),1)
  | start,count+1,_ =>
      let next := BinaryNaturalOperations.add start 1
      let rest := enumerate k v next.1 count (by rw [BinaryNaturalOperations.add_value]; omega)
      ((⟨v,⟨start,by omega⟩⟩::rest.1.1,rest.1.2+8),rest.2+next.2+4)

private theorem enumerate_value {m : ℕ} (k : Vector ℕ m) (v : Fin m) (start count : ℕ)
    (fits : start+count≤k[v.val]) : (enumerate k v start count fits).1=cloneFrom k v start count fits := by
  induction count generalizing start with
  | zero => rfl
  | succ count ih => simp only [enumerate,ih,BinaryNaturalOperations.add_value,cloneFrom]

private def incrementBudget {R : Type*} [Semiring R] (B : R) : R := BinaryRawRational.budget (B+1)+8

private theorem enumerate_paid {m B : ℕ} (k : Vector ℕ m) (v : Fin m) (start count : ℕ)
    (fits : start+count≤k[v.val]) (width : start+count≤B) :
    (enumerate k v start count fits).2≤count*incrementBudget B+1 := by
  induction count generalizing start with
  | zero => simp only [enumerate,zero_mul,zero_add,le_refl]
  | succ count ih =>
      let next := BinaryNaturalOperations.add start 1
      have same : next.1=start+1 := BinaryNaturalOperations.add_value ..
      have tail := ih next.1 (by rw [same]; omega) (by rw [same]; omega)
      have a : start.size≤B+1 := (BinaryNaturalOperations.size_le_self start).trans (by omega)
      have b : (1 : ℕ).size≤B+1 := (BinaryNaturalOperations.size_le_self 1).trans (by omega)
      have step : next.2+4 ≤ incrementBudget B := by
        unfold incrementBudget
        exact Nat.add_le_add_right (BinaryNaturalOperations.add_paid a b) 4
      change (enumerate k v next.1 count _).2+next.2+4 ≤ (count+1)*incrementBudget B+1
      rw [Nat.add_mul,Nat.one_mul]
      omega

private def readCount {m : ℕ} (k : Vector ℕ m) (v : Fin m) :
    {count : ℕ // count=k[v.val]} × ℕ :=
  let count := BinaryVectorAccess.read k v
  (⟨count.1,BinaryVectorAccess.read_value k v⟩,count.2)

private theorem readCount_value {m : ℕ} (k : Vector ℕ m) (v : Fin m) :
    (readCount k v).1.val=k[v.val] := (readCount k v).1.property

private def rows {m : ℕ} (k : Vector ℕ m) : List (Fin m) → (List (Clone k) × ℕ) × ℕ
  | [] => (([],1),1)
  | v::vs =>
      let count := readCount k v
      let row := enumerate k v 0 count.1.val (by rw [count.1.property,zero_add])
      let tail := rows k vs
      let copy := 2*row.1.1.length+6
      ((row.1.1++tail.1.1,row.1.2+tail.1.2+copy),count.2+row.2+tail.2+copy)

private theorem rows_value {m : ℕ} (k : Vector ℕ m) (vertices : List (Fin m)) :
    (rows k vertices).1=cloneRows k vertices := by
  induction vertices with
  | nil => rfl
  | cons v tail ih => simp only [rows,enumerate_value,readCount_value,ih,cloneRows,Nat.add_assoc]

private def rowOverhead {R : Type*} [Semiring R] (B : R) : R := BinaryVectorAccess.budget (B+1)+7

set_option maxHeartbeats 650000 in
private theorem rows_paid {m B : ℕ} (k : Vector ℕ m) (vertices : List (Fin m)) (base : m≤B)
    (fits : ∀ v : Fin m, k[v.val]≤B) :
    (rows k vertices).2≤(vertices.map fun v => k[v.val]).sum*(incrementBudget B+2)+
      vertices.length*rowOverhead B+1 := by
  induction vertices with
  | nil => simp only [rows,List.map_nil,List.sum_nil,List.length_nil,zero_mul,zero_add,le_refl]
  | cons v tail ih =>
      let count := readCount k v
      let row := enumerate k v 0 count.1.val (by rw [count.1.property,zero_add])
      have fitsCount : 0+count.1.val ≤ B := by simpa only [zero_add,count.1.property] using fits v
      have paid : row.2 ≤ count.1.val*incrementBudget B+1 := enumerate_paid k v 0 count.1.val _ fitsCount
      have read : count.2≤BinaryVectorAccess.budget (B+1) := BinaryVectorAccess.read_paid k v
        ((BinaryNaturalOperations.size_le_self m).trans (base.trans (Nat.le_succ B)))
      have len : row.1.1.length=count.1.val := by
        simp only [row,enumerate_value,cloneFrom_length]
      have same : count.1.val=k[v.val] := count.1.property
      change count.2+row.2+(rows k tail).2+(2*row.1.1.length+6)≤_
      rw [same] at paid
      rw [len,same]
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.add_mul,Nat.mul_add,Nat.one_mul] at ih ⊢
      unfold rowOverhead at ih ⊢
      omega

private theorem equal_value (a b : ℕ) : (equalNatural a b).1=decide (a=b) := by
  apply Bool.eq_iff_iff.mpr
  simp only [equalNatural_value,decide_eq_true_eq]

private def coordinates {m : ℕ} {k : Vector ℕ m} (a : Clone k) : Fin m × ℕ := (a.1,a.2.val)

private def cell {m N : ℕ} {k : Vector ℕ m} (P : Input m) (labels : Vector (Clone k) N)
    (i j : Fin N) : Bool × ℕ :=
  let a := BinaryVectorAccess.read labels i
  let b := BinaryVectorAccess.read labels j
  let left := coordinates a.1
  let right := coordinates b.1
  let fiber := equalNatural left.1.val right.1.val
  let advance := BinaryNaturalOperations.add left.2 1
  let next := equalNatural right.2 advance.1
  let width := BinaryVectorAccess.read k left.1
  let last := equalNatural advance.1 width.1
  let first := equalNatural right.2 0
  let row := BinaryVectorAccess.read P.adjacency left.1
  let linked := BinaryVectorAccess.read row.1 right.1
  ((fiber.1 && next.1) || (last.1 && first.1 && linked.1),
    a.2+b.2+fiber.2+advance.2+next.2+width.2+last.2+first.2+row.2+linked.2+12)

attribute [local irreducible] coordinates in
private theorem cell_value {m N : ℕ} {k : Vector ℕ m} (P : Input m) (labels : Vector (Clone k) N)
    (i j : Fin N) : (cell P labels i j).1=chainAdj P k labels[i.val] labels[j.val] := by
  unfold cell
  dsimp only
  rw [congrArg coordinates (BinaryVectorAccess.read_value labels i),congrArg coordinates (BinaryVectorAccess.read_value labels j)]
  simp only [chainAdj,coordinates,BinaryVectorAccess.read_value,equal_value,BinaryNaturalOperations.add_value,Fin.val_inj]

private def cellBudget {R : Type*} [Semiring R] (B : R) : R :=
  5*BinaryVectorAccess.budget (B+1)+(BinaryRawRational.budget (B+1)+4)+4*(64*(B+2)^2)+12

private theorem cell_paid {m N B : ℕ} {k : Vector ℕ m} (P : Input m) (labels : Vector (Clone k) N)
    (i j : Fin N) (base : m≤B) (expanded : N≤B) (counts : ∀ u : Fin m, k[u.val]≤B) :
    (cell P labels i j).2≤cellBudget B := by
  let a := BinaryVectorAccess.read labels i
  let b := BinaryVectorAccess.read labels j
  let advanced := BinaryNaturalOperations.add a.1.2.val 1
  let width := BinaryVectorAccess.read k a.1.1
  let row := BinaryVectorAccess.read P.adjacency a.1.1
  have numeric (x : ℕ) (h : x≤B+1) : x.size≤B+1 := (BinaryNaturalOperations.size_le_self x).trans h
  have baseWidth := numeric m (base.trans (Nat.le_succ _))
  have expandedWidth := numeric N (expanded.trans (Nat.le_succ _))
  have head := BinaryVectorAccess.read_paid labels i expandedWidth
  have tail := BinaryVectorAccess.read_paid labels j expandedWidth
  have fiber := equalNatural_paid (a.1.1.isLt.le.trans (base.trans (Nat.le_succ _)))
    (b.1.1.isLt.le.trans (base.trans (Nat.le_succ _)))
  have ai : a.1.2.val≤B := a.1.2.isLt.le.trans (counts a.1.1)
  have bi : b.1.2.val≤B+1 := b.1.2.isLt.le.trans ((counts b.1.1).trans (Nat.le_succ _))
  have ad : advanced.1≤B+1 := by
    rw [show advanced.1=a.1.2.val+1 from BinaryNaturalOperations.add_value ..]
    exact Nat.add_le_add_right ai 1
  have wd : width.1≤B+1 := by
    rw [show width.1=k[a.1.1.val] from BinaryVectorAccess.read_value ..]
    exact (counts _).trans (Nat.le_succ _)
  have inc := BinaryNaturalOperations.add_paid (numeric _ (ai.trans (Nat.le_succ _))) (numeric 1 (Nat.le_add_left _ _))
  have next := equalNatural_paid bi ad
  have liveWidth := BinaryVectorAccess.read_paid k a.1.1 baseWidth
  have last := equalNatural_paid ad wd
  have first := equalNatural_paid bi (Nat.zero_le _)
  have graphRow := BinaryVectorAccess.read_paid P.adjacency a.1.1 baseWidth
  have link := BinaryVectorAccess.read_paid row.1 b.1.1 baseWidth
  change a.2 ≤ _ at head
  change b.2 ≤ _ at tail
  change advanced.2 ≤ _ at inc
  change width.2 ≤ _ at liveWidth
  change row.2 ≤ _ at graphRow
  change a.2+b.2+(equalNatural a.1.1.val b.1.1.val).2+advanced.2+
      (equalNatural b.1.2.val advanced.1).2+width.2+(equalNatural advanced.1 width.1).2+
      (equalNatural b.1.2.val 0).2+row.2+(BinaryVectorAccess.read row.1 b.1.1).2+12≤cellBudget B
  change _ ≤ 64*(B+2)^2 at fiber next last first
  unfold cellBudget
  omega

private def row {m N : ℕ} {k : Vector ℕ m} (P : Input m) (labels : Vector (Clone k) N)
    (i : Fin N) : (Vector Bool N × ℕ) × ℕ :=
  runWithChildWork fun j => let edge := cell P labels i j; ((edge.1,0),edge.2)

private def matrix {m N : ℕ} {k : Vector ℕ m} (P : Input m) (labels : Vector (Clone k) N) :
    (Vector (Vector Bool N) N × ℕ) × ℕ :=
  runWithChildWork fun i => let edges := row P labels i; ((edges.1.1,0),edges.2)

private theorem matrix_value {m N : ℕ} {k : Vector ℕ m} (P : Input m) (labels : Vector (Clone k) N) :
    (matrix P labels).1.1=Vector.ofFn (fun i : Fin N => Vector.ofFn (fun j : Fin N =>
      chainAdj P k labels[i.val] labels[j.val])) := by
  simp only [matrix,row,runWithChildWork_value,cell_value]

private def matrixBudget {R : Type*} [Semiring R] (B : R) : R := childCeiling B 0 (childCeiling B 0 (cellBudget B))

def budget {R : Type*} [Semiring R] (B : R) : R := matrixBudget B+B*(incrementBudget B+2)+B*rowOverhead B+1

open Polynomial in
theorem budget_eval (B : Polynomial ℕ) (x : ℕ) : (budget B).eval x=budget (B.eval x) := by
  simp only [budget,matrixBudget,incrementBudget,rowOverhead,cellBudget,childCeiling,
    BinaryVectorAccess.budget,BinaryRawRational.budget,
    eval_add,eval_mul,eval_pow,eval_ofNat,eval_zero,eval_one]

theorem budget_mono {B C : ℕ} (bound : B≤C) : budget B≤budget C := by
  unfold budget matrixBudget incrementBudget rowOverhead childCeiling cellBudget BinaryVectorAccess.budget BinaryRawRational.budget
  gcongr

set_option maxHeartbeats 700000 in
private theorem matrix_paid {m N B : ℕ} {k : Vector ℕ m} (P : Input m) (labels : Vector (Clone k) N)
    (base : m≤B) (expanded : N≤B) (counts : ∀ u : Fin m, k[u.val]≤B) : (matrix P labels).2 ≤ matrixBudget B := by
  have perRow (i : Fin N) : (row P labels i).2≤childCeiling N 0 (cellBudget B) := by
    let f (j : Fin N) := (((cell P labels i j).1,0),(cell P labels i j).2)
    change (runWithChildWork f).2 ≤ _
    exact (runWithChildWork_paid f (fun _ => Nat.le_refl 0) (fun j => cell_paid P labels i j base expanded counts)).trans
      (childBudget_le ..)
  have all : (matrix P labels).2≤childCeiling N 0 (childCeiling N 0 (cellBudget B)) := by
    let f (i : Fin N) := (((row P labels i).1.1,0),(row P labels i).2)
    change (runWithChildWork f).2 ≤ _
    exact (runWithChildWork_paid f (fun _ => Nat.le_refl 0) perRow).trans (childBudget_le ..)
  apply all.trans
  unfold matrixBudget childCeiling
  gcongr

private def fromRows {m : ℕ} (P : Input m) (average : Code) (k : Vector ℕ m) (level : ℕ)
    (r : List (Clone k) × ℕ) (sizeEq : r.1.length=(cloneList k).length) : Chain k × ℕ :=
  let N := r.1.length
  let labels : Vector (Clone k) N := ⟨r.1.toArray,by simp [N]⟩
  let edges := matrix P labels
  ({size:=N,size_eq:=sizeEq,labels:=labels,data:=⟨edges.1.1,Vector.replicate N average,Vector.replicate N Code.one⟩,
    cutoff:=level,work:=r.2+10*m+60*N^2+40*N+35},edges.2)

def materialize {m : ℕ} (P : Input m) (average : Code) (k : Vector ℕ m) (level : ℕ) : Chain k × ℕ :=
  let r := rows k (List.finRange m)
  let out := fromRows P average k level r.1 (congrArg (fun xs => xs.1.length) (rows_value k _))
  (out.1,out.2+r.2)

private theorem fromRows_value {m : ℕ} (P : Input m) (average : Code) (k : Vector ℕ m) (level : ℕ)
    (r : List (Clone k) × ℕ) (same : r=cloneRows k (List.finRange m)) :
    (fromRows P average k level r (congrArg (fun xs => xs.1.length) same)).1=materializeWith P average k level := by
  subst r
  simp only [fromRows,materializeWith,matrix_value]

theorem materialize_value {m : ℕ} (P : Input m) (average : Code) (k : Vector ℕ m) (level : ℕ) :
    (materialize P average k level).1=materializeWith P average k level :=
  fromRows_value P average k level _ (rows_value k _)

private theorem count_le_clones {m : ℕ} (k : Vector ℕ m) (i : Fin m) : k[i.val]≤(cloneList k).length := by
  rw [cloneList_length]
  change k[i.val] ≤ Fintype.card (Σ u : Fin m, Fin k[u.val])
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  exact Finset.single_le_sum (f := fun u : Fin m => k[u.val]) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)

theorem materialize_paid {m B : ℕ} (P : Input m) (average : Code) (k : Vector ℕ m) (level : ℕ)
    (base : m≤B) (expanded : (cloneList k).length≤B) :
    (materialize P average k level).2≤budget B := by
  let r := rows k (List.finRange m)
  let out := fromRows P average k level r.1 (congrArg (fun xs => xs.1.length) (rows_value k _))
  have known (v : Fin m) : k[v.val]≤B := (count_le_clones k v).trans expanded
  have size : r.1.1.length=(cloneList k).length := congrArg (fun xs => xs.1.length) (rows_value k _)
  have paid : out.2 ≤ matrixBudget B := matrix_paid _ _ base (size.le.trans expanded) known
  have sum : ((List.finRange m).map fun v => k[v.val]).sum=(cloneList k).length := by
    rw [cloneList_length,Fintype.card_sigma]
    simp only [Fintype.card_fin]
    rw [← List.sum_toFinset _ (List.nodup_finRange m)]
    have allVertices : (List.finRange m).toFinset=Finset.univ := by ext v; simp
    rw [allVertices]
  have labels : r.2≤B*(incrementBudget B+2)+B*rowOverhead B+1 := by
    have scan := rows_paid k (List.finRange m) base known
    rw [sum,List.length_finRange] at scan
    exact scan.trans (Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul_right _ expanded)
      (Nat.mul_le_mul_right _ base)) 1)
  change out.2+r.2≤budget B
  unfold budget
  omega

end DirectedFlowCutGap.BinaryUniformChainControl
