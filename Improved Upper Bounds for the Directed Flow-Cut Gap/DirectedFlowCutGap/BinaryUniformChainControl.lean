import DirectedFlowCutGap.EncodedUniformChain
import DirectedFlowCutGap.BinaryEdgeGadget
import DirectedFlowCutGap.ClosedBooleanMatrix
import DirectedFlowCutGap.ClosedCloneVector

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

private abbrev CountAccess {m : ℕ} (k : Vector ℕ m) :=
  (v : Fin m) → {count : ℕ // count=k[v.val]} × ℕ

private abbrev LabelBuilder {m : ℕ} (k : Vector ℕ m) :=
  {N : ℕ} → Vector (Clone k) N → (Fin N → Clone k × ℕ) × ℕ

private def typedCounts {m : ℕ} (k : Vector ℕ m) : CountAccess k := fun v =>
  let count := BinaryVectorAccess.read k v
  (⟨count.1,BinaryVectorAccess.read_value k v⟩,count.2)

private def rows {m : ℕ} {k : Vector ℕ m} (counts : CountAccess k) :
    List (Fin m) → (List (Clone k) × ℕ) × ℕ
  | [] => (([],1),1)
  | v::vs =>
      let count := counts v
      let row := enumerate k v 0 count.1.val (by rw [count.1.property,zero_add])
      let tail := rows counts vs
      let copy := 2*row.1.1.length+6
      ((row.1.1++tail.1.1,row.1.2+tail.1.2+copy),count.2+row.2+tail.2+copy)

private theorem rows_value {m : ℕ} {k : Vector ℕ m} (counts : CountAccess k) (vertices : List (Fin m)) :
    (rows counts vertices).1=cloneRows k vertices := by
  induction vertices with
  | nil => rfl
  | cons v tail ih => simp only [rows,enumerate_value,(counts v).1.property,ih,cloneRows,Nat.add_assoc]

set_option maxHeartbeats 650000 in
private theorem rows_paid {m B countFee : ℕ} {k : Vector ℕ m} (counts : CountAccess k)
    (metered : ∀ v, (counts v).2≤countFee) (vertices : List (Fin m))
    (fits : ∀ v : Fin m, k[v.val]≤B) :
    (rows counts vertices).2≤(vertices.map fun v => k[v.val]).sum*(incrementBudget B+2)+
      vertices.length*(countFee+7)+1 := by
  induction vertices with
  | nil => simp only [rows,List.map_nil,List.sum_nil,List.length_nil,zero_mul,zero_add,le_refl]
  | cons v tail ih =>
      let count := counts v
      let row := enumerate k v 0 count.1.val (by rw [count.1.property,zero_add])
      have fitsCount : 0+count.1.val ≤ B := by simpa only [zero_add,count.1.property] using fits v
      have paid : row.2 ≤ count.1.val*incrementBudget B+1 := enumerate_paid k v 0 count.1.val _ fitsCount
      have read : count.2≤countFee := metered v
      have len : row.1.1.length=count.1.val := by
        simp only [row,enumerate_value,cloneFrom_length]
      have same : count.1.val=k[v.val] := count.1.property
      change count.2+row.2+(rows counts tail).2+(2*row.1.1.length+6)≤_
      rw [same] at paid
      rw [len,same]
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.add_mul,Nat.mul_add,Nat.one_mul] at ih ⊢
      omega

private theorem equal_value (a b : ℕ) : (equalNatural a b).1=decide (a=b) := by
  apply Bool.eq_iff_iff.mpr
  simp only [equalNatural_value,decide_eq_true_eq]

private def coordinates {m : ℕ} {k : Vector ℕ m} (a : Clone k) : Fin m × ℕ := (a.1,a.2.val)

private def cell {m N : ℕ} {k : Vector ℕ m} (adjacent : Fin m → Fin m → Bool × ℕ)
    (counts : CountAccess k) (labels : Fin N → Clone k × ℕ) (i j : Fin N) : Bool × ℕ :=
  let a := labels i
  let b := labels j
  let left := coordinates a.1
  let right := coordinates b.1
  let fiber := equalNatural left.1.val right.1.val
  let advance := BinaryNaturalOperations.add left.2 1
  let next := equalNatural right.2 advance.1
  let width := counts left.1
  let last := equalNatural advance.1 width.1.val
  let first := equalNatural right.2 0
  let linked := adjacent left.1 right.1
  ((fiber.1 && next.1) || (last.1 && first.1 && linked.1),
    a.2+b.2+fiber.2+advance.2+next.2+width.2+last.2+first.2+linked.2+12)

private theorem cell_value {m N : ℕ} {k : Vector ℕ m} (P : Input m)
    (adjacent : Fin m → Fin m → Bool × ℕ) (sound : ∀ u v, (adjacent u v).1=P.adjacency[u.val][v.val])
    (counts : CountAccess k) (labels : Vector (Clone k) N) (readLabel : Fin N → Clone k × ℕ)
    (labelValue : ∀ i, (readLabel i).1=labels[i.val]) (i j : Fin N) :
    (cell adjacent counts readLabel i j).1=chainAdj P k labels[i.val] labels[j.val] := by
  have countValue (v : Fin m) : (counts v).1.val=k[v.val] := (counts v).1.property
  have positionValue (index : Fin N) : (readLabel index).1.2.val=labels[index.val].2.val :=
    congrArg (fun label : Clone k => label.2.val) (labelValue index)
  simp only [cell,chainAdj,coordinates,labelValue,positionValue,countValue,equal_value,
    BinaryNaturalOperations.add_value,Fin.val_inj,sound]

private def cellBudget {R : Type*} [Semiring R] (B structuralFee adjacencyFee : R) : R :=
  structuralFee+(BinaryRawRational.budget (B+1)+4)+4*(64*(B+2)^2)+adjacencyFee+12

private theorem cell_paid {m N B adjacencyFee countFee labelFee : ℕ} {k : Vector ℕ m}
    (adjacent : Fin m → Fin m → Bool × ℕ) (adjacencyPaid : ∀ u v, (adjacent u v).2≤adjacencyFee)
    (counts : CountAccess k) (countPaid : ∀ v, (counts v).2≤countFee)
    (labels : Fin N → Clone k × ℕ) (labelPaid : ∀ i, (labels i).2≤labelFee)
    (i j : Fin N) (base : m≤B) (fits : ∀ u : Fin m, k[u.val]≤B) :
    (cell adjacent counts labels i j).2≤cellBudget B (2*labelFee+countFee) adjacencyFee := by
  let a := labels i
  let b := labels j
  let advanced := BinaryNaturalOperations.add a.1.2.val 1
  let width := counts a.1.1
  have numeric (x : ℕ) (h : x≤B+1) : x.size≤B+1 := (BinaryNaturalOperations.size_le_self x).trans h
  have head : a.2≤labelFee := labelPaid i
  have tail : b.2≤labelFee := labelPaid j
  have fiber := equalNatural_paid (a.1.1.isLt.le.trans (base.trans (Nat.le_succ _)))
    (b.1.1.isLt.le.trans (base.trans (Nat.le_succ _)))
  have ai : a.1.2.val≤B := a.1.2.isLt.le.trans (fits a.1.1)
  have bi : b.1.2.val≤B+1 := b.1.2.isLt.le.trans ((fits b.1.1).trans (Nat.le_succ _))
  have ad : advanced.1≤B+1 := by
    rw [show advanced.1=a.1.2.val+1 from BinaryNaturalOperations.add_value ..]
    exact Nat.add_le_add_right ai 1
  have wd : width.1.val≤B+1 := by
    rw [width.1.property]
    exact (fits a.1.1).trans (Nat.le_succ _)
  have inc := BinaryNaturalOperations.add_paid (numeric _ (ai.trans (Nat.le_succ _))) (numeric 1 (Nat.le_add_left _ _))
  have next := equalNatural_paid bi ad
  have liveWidth : width.2≤countFee := countPaid a.1.1
  have last := equalNatural_paid ad wd
  have first := equalNatural_paid bi (Nat.zero_le _)
  have link := adjacencyPaid a.1.1 b.1.1
  change advanced.2 ≤ _ at inc
  change a.2+b.2+(equalNatural a.1.1.val b.1.1.val).2+advanced.2+
      (equalNatural b.1.2.val advanced.1).2+width.2+(equalNatural advanced.1 width.1.val).2+
      (equalNatural b.1.2.val 0).2+(adjacent a.1.1 b.1.1).2+12 ≤ _
  change _ ≤ 64*(B+2)^2 at fiber next last first
  unfold cellBudget
  omega

private def row {m N : ℕ} {k : Vector ℕ m} (adjacent : Fin m → Fin m → Bool × ℕ)
    (counts : CountAccess k) (labels : Fin N → Clone k × ℕ) (i : Fin N) : (Vector Bool N × ℕ) × ℕ :=
  runWithChildWork fun j => let edge := cell adjacent counts labels i j; ((edge.1,0),edge.2)

private def matrix {m N : ℕ} {k : Vector ℕ m} (adjacent : Fin m → Fin m → Bool × ℕ)
    (counts : CountAccess k) (labels : Fin N → Clone k × ℕ) : (Vector (Vector Bool N) N × ℕ) × ℕ :=
  runWithChildWork fun i => let edges := row adjacent counts labels i; ((edges.1.1,0),edges.2)

private theorem matrix_value {m N : ℕ} {k : Vector ℕ m} (P : Input m)
    (adjacent : Fin m → Fin m → Bool × ℕ) (sound : ∀ u v, (adjacent u v).1=P.adjacency[u.val][v.val])
    (counts : CountAccess k) (labels : Vector (Clone k) N) (readLabel : Fin N → Clone k × ℕ)
    (labelValue : ∀ i, (readLabel i).1=labels[i.val]) :
    (matrix adjacent counts readLabel).1.1=Vector.ofFn (fun i : Fin N => Vector.ofFn (fun j : Fin N =>
      chainAdj P k labels[i.val] labels[j.val])) := by
  simp only [matrix,row,runWithChildWork_value,cell_value P adjacent sound counts labels readLabel labelValue]

private def matrixBudget {R : Type*} [Semiring R] (B structuralFee adjacencyFee : R) : R :=
  childCeiling B 0 (childCeiling B 0 (cellBudget B structuralFee adjacencyFee))

private def budgetWith {R : Type*} [Semiring R] (B structuralFee countFee adjacencyFee : R) : R :=
  matrixBudget B structuralFee adjacencyFee+B*(incrementBudget B+2)+B*(countFee+7)+1

def budget {R : Type*} [Semiring R] (B : R) : R :=
  let readFee := BinaryVectorAccess.budget (B+1)
  budgetWith B (3*readFee) readFee (2*readFee)

open Polynomial in
theorem budget_eval (B : Polynomial ℕ) (x : ℕ) : (budget B).eval x=budget (B.eval x) := by
  simp only [budget,budgetWith,matrixBudget,incrementBudget,cellBudget,childCeiling,
    BinaryVectorAccess.budget,BinaryRawRational.budget,
    eval_add,eval_mul,eval_pow,eval_ofNat,eval_zero,eval_one]

theorem budget_mono {B C : ℕ} (bound : B≤C) : budget B≤budget C := by
  unfold budget budgetWith matrixBudget incrementBudget childCeiling cellBudget BinaryVectorAccess.budget BinaryRawRational.budget
  dsimp only
  gcongr

set_option maxHeartbeats 700000 in
private theorem matrix_paid {m N B adjacencyFee countFee labelFee : ℕ} {k : Vector ℕ m}
    (adjacent : Fin m → Fin m → Bool × ℕ) (adjacencyPaid : ∀ u v, (adjacent u v).2≤adjacencyFee)
    (counts : CountAccess k) (countPaid : ∀ v, (counts v).2≤countFee)
    (labels : Fin N → Clone k × ℕ) (labelPaid : ∀ i, (labels i).2≤labelFee)
    (base : m≤B) (expanded : N≤B) (fits : ∀ u : Fin m, k[u.val]≤B) :
    (matrix adjacent counts labels).2 ≤ matrixBudget B (2*labelFee+countFee) adjacencyFee := by
  let fee := cellBudget B (2*labelFee+countFee) adjacencyFee
  have perRow (i : Fin N) : (row adjacent counts labels i).2≤childCeiling N 0 fee := by
    let f (j : Fin N) := (((cell adjacent counts labels i j).1,0),(cell adjacent counts labels i j).2)
    change (runWithChildWork f).2 ≤ _
    exact (runWithChildWork_paid f (fun _ => Nat.le_refl 0) (fun j =>
      cell_paid adjacent adjacencyPaid counts countPaid labels labelPaid i j base fits)).trans (childBudget_le ..)
  have all : (matrix adjacent counts labels).2≤childCeiling N 0 (childCeiling N 0 fee) := by
    let f (i : Fin N) := (((row adjacent counts labels i).1.1,0),(row adjacent counts labels i).2)
    change (runWithChildWork f).2 ≤ _
    exact (runWithChildWork_paid f (fun _ => Nat.le_refl 0) perRow).trans (childBudget_le ..)
  apply all.trans
  unfold matrixBudget childCeiling
  gcongr

private def labelsOf {m : ℕ} {k : Vector ℕ m} (xs : List (Clone k)) : Vector (Clone k) xs.length :=
  ⟨xs.toArray,by simp⟩

private def fromRows {m : ℕ} (adjacent : Fin m → Fin m → Bool × ℕ)
    (average : Code) (k : Vector ℕ m) (counts : CountAccess k) (buildLabels : LabelBuilder k)
    (level : ℕ) (r : List (Clone k) × ℕ) (sizeEq : r.1.length=(cloneList k).length) : Chain k × ℕ :=
  let N := r.1.length
  let labels := labelsOf r.1
  let stored := buildLabels labels
  let edges := matrix adjacent counts stored.1
  ({size:=N,size_eq:=sizeEq,labels:=labels,data:=⟨edges.1.1,Vector.replicate N average,Vector.replicate N Code.one⟩,
    cutoff:=level,work:=r.2+10*m+60*N^2+40*N+35},edges.2+stored.2)

private def materializeUsing {m : ℕ} (adjacent : Fin m → Fin m → Bool × ℕ)
    (average : Code) (k : Vector ℕ m) (counts : CountAccess k) (buildLabels : LabelBuilder k)
    (level : ℕ) : Chain k × ℕ :=
  let r := rows counts (List.finRange m)
  let out := fromRows adjacent average k counts buildLabels level r.1
    (congrArg (fun xs => xs.1.length) (rows_value counts _))
  (out.1,out.2+r.2)

private theorem fromRows_value {m : ℕ} (P : Input m) (adjacent : Fin m → Fin m → Bool × ℕ)
    (sound : ∀ u v, (adjacent u v).1=P.adjacency[u.val][v.val])
    (average : Code) (k : Vector ℕ m) (counts : CountAccess k) (buildLabels : LabelBuilder k)
    (labelValue : ∀ {N : ℕ} (labels : Vector (Clone k) N) (i : Fin N),
      ((buildLabels labels).1 i).1=labels[i.val]) (level : ℕ) (r : List (Clone k) × ℕ)
    (same : r=cloneRows k (List.finRange m)) :
    (fromRows adjacent average k counts buildLabels level r (congrArg (fun xs => xs.1.length) same)).1=
      materializeWith P average k level := by
  subst r
  simp only [fromRows,materializeWith,matrix_value P adjacent sound counts _ _ (labelValue _),labelsOf]

private theorem materializeUsing_value {m : ℕ} (P : Input m) (adjacent : Fin m → Fin m → Bool × ℕ)
    (sound : ∀ u v, (adjacent u v).1=P.adjacency[u.val][v.val])
    (average : Code) (k : Vector ℕ m) (counts : CountAccess k) (buildLabels : LabelBuilder k)
    (labelValue : ∀ {N : ℕ} (labels : Vector (Clone k) N) (i : Fin N),
      ((buildLabels labels).1 i).1=labels[i.val]) (level : ℕ) :
    (materializeUsing adjacent average k counts buildLabels level).1=materializeWith P average k level :=
  fromRows_value P adjacent sound average k counts buildLabels labelValue level _ (rows_value counts _)

private def typedAdjacency {m : ℕ} (P : Input m) (u v : Fin m) : Bool × ℕ :=
  let row := BinaryVectorAccess.read P.adjacency u
  let linked := BinaryVectorAccess.read row.1 v
  (linked.1,row.2+linked.2)

private def typedLabels {m : ℕ} (k : Vector ℕ m) : LabelBuilder k :=
  fun labels => (BinaryVectorAccess.read labels,0)

def materialize {m : ℕ} (P : Input m) (average : Code) (k : Vector ℕ m) (level : ℕ) : Chain k × ℕ :=
  materializeUsing (typedAdjacency P) average k (typedCounts k) (typedLabels k) level

theorem materialize_value {m : ℕ} (P : Input m) (average : Code) (k : Vector ℕ m) (level : ℕ) :
    (materialize P average k level).1=materializeWith P average k level :=
  materializeUsing_value P (typedAdjacency P) (fun _ _ => by simp only [typedAdjacency,BinaryVectorAccess.read_value])
    average k (typedCounts k) (typedLabels k) (fun labels i => BinaryVectorAccess.read_value labels i) level

private theorem count_le_clones {m : ℕ} (k : Vector ℕ m) (i : Fin m) : k[i.val]≤(cloneList k).length := by
  rw [cloneList_length]
  change k[i.val] ≤ Fintype.card (Σ u : Fin m, Fin k[u.val])
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  exact Finset.single_le_sum (f := fun u : Fin m => k[u.val]) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)

private theorem clone_count_sum {m : ℕ} (k : Vector ℕ m) :
    ((List.finRange m).map fun v => k[v.val]).sum=(cloneList k).length := by
  rw [cloneList_length,Fintype.card_sigma]
  simp only [Fintype.card_fin]
  rw [← List.sum_toFinset _ (List.nodup_finRange m)]
  have all : (List.finRange m).toFinset=Finset.univ := by ext v; simp
  rw [all]

def cloneRowsMeasured {m : ℕ} (k : Vector ℕ m) : (List (Clone k) × ℕ) × ℕ :=
  rows (typedCounts k) (List.finRange m)

theorem cloneRowsMeasured_value {m : ℕ} (k : Vector ℕ m) :
    (cloneRowsMeasured k).1=cloneRows k (List.finRange m) := rows_value (typedCounts k) _

def cloneRowsBudget {R : Type*} [Semiring R] (B : R) : R :=
  B*(incrementBudget B+2)+B*(BinaryVectorAccess.budget B+7)+1

theorem cloneRowsMeasured_paid {m B : ℕ} (k : Vector ℕ m) (vertices : m ≤ B)
    (clones : (cloneList k).length ≤ B) : (cloneRowsMeasured k).2 ≤ cloneRowsBudget B := by
  have width := (BinaryNaturalOperations.size_le_self m).trans vertices
  have counts (v : Fin m) : (typedCounts k v).2 ≤ BinaryVectorAccess.budget B :=
    BinaryVectorAccess.read_paid k v width
  have scan := rows_paid (typedCounts k) counts (List.finRange m)
    (fun v => (count_le_clones k v).trans clones)
  rw [clone_count_sum,List.length_finRange] at scan
  exact scan.trans (Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul_right _ clones)
    (Nat.mul_le_mul_right _ vertices)) 1)

theorem cloneRowsBudget_mono {B C : ℕ} (width : B ≤ C) : cloneRowsBudget B ≤ cloneRowsBudget C := by
  unfold cloneRowsBudget incrementBudget BinaryRawRational.budget BinaryVectorAccess.budget
  gcongr

theorem cloneRowsBudget_eval (B : Polynomial ℕ) (x : ℕ) :
    (cloneRowsBudget B).eval x=cloneRowsBudget (B.eval x) := by
  simp only [cloneRowsBudget,incrementBudget,BinaryRawRational.budget,BinaryVectorAccess.budget,
    Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_one,Polynomial.eval_ofNat]

set_option maxHeartbeats 700000 in
private theorem materializeUsing_paid {m B adjacencyFee countFee labelFee encodeFee : ℕ}
    (adjacent : Fin m → Fin m → Bool × ℕ) (adjacencyPaid : ∀ u v, (adjacent u v).2≤adjacencyFee)
    (average : Code) (k : Vector ℕ m) (counts : CountAccess k) (countPaid : ∀ v, (counts v).2≤countFee)
    (buildLabels : LabelBuilder k)
    (labelPaid : ∀ {N : ℕ} (labels : Vector (Clone k) N), N≤B →
      (buildLabels labels).2≤encodeFee ∧ ∀ i, ((buildLabels labels).1 i).2≤labelFee)
    (level : ℕ) (base : m≤B) (expanded : (cloneList k).length≤B) :
    (materializeUsing adjacent average k counts buildLabels level).2 ≤
      budgetWith B (2*labelFee+countFee) countFee adjacencyFee+encodeFee := by
  let r := rows counts (List.finRange m)
  let stored := buildLabels (labelsOf r.1.1)
  have known (v : Fin m) : k[v.val]≤B := (count_le_clones k v).trans expanded
  have size : r.1.1.length=(cloneList k).length := congrArg (fun xs => xs.1.length) (rows_value counts _)
  have dim : r.1.1.length≤B := size.le.trans expanded
  have buildPaid : stored.2≤encodeFee := (labelPaid _ dim).1
  have lookupPaid : ∀ i, (stored.1 i).2≤labelFee := (labelPaid _ dim).2
  have paid := matrix_paid adjacent adjacencyPaid counts countPaid stored.1 lookupPaid base dim known
  have labels : r.2≤B*(incrementBudget B+2)+B*(countFee+7)+1 := by
    have scan := rows_paid counts countPaid (List.finRange m) known
    rw [clone_count_sum,List.length_finRange] at scan
    exact scan.trans (Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul_right _ expanded)
      (Nat.mul_le_mul_right _ base)) 1)
  change (matrix adjacent counts stored.1).2+stored.2+r.2 ≤ _
  unfold budgetWith
  omega

theorem materialize_paid {m B : ℕ} (P : Input m) (average : Code) (k : Vector ℕ m) (level : ℕ)
    (base : m≤B) (expanded : (cloneList k).length≤B) :
    (materialize P average k level).2 ≤ budget B := by
  let fee := BinaryVectorAccess.budget (B+1)
  have width := (BinaryNaturalOperations.size_le_self m).trans (base.trans (Nat.le_succ B))
  have charge (u v : Fin m) : (typedAdjacency P u v).2 ≤ 2*fee :=
    (Nat.add_le_add (BinaryVectorAccess.read_paid P.adjacency u width)
      (BinaryVectorAccess.read_paid (BinaryVectorAccess.read P.adjacency u).1 v width)).trans_eq (two_mul _).symm
  have counts (v : Fin m) : (typedCounts k v).2≤fee := BinaryVectorAccess.read_paid k v width
  have labels {N : ℕ} (values : Vector (Clone k) N) (fit : N≤B) :
      (typedLabels k values).2≤0 ∧ ∀ i, ((typedLabels k values).1 i).2≤fee :=
    ⟨Nat.le_refl 0,fun i => BinaryVectorAccess.read_paid values i
      ((BinaryNaturalOperations.size_le_self N).trans (fit.trans (Nat.le_succ B)))⟩
  have paid := materializeUsing_paid (typedAdjacency P) charge average k (typedCounts k) counts (typedLabels k)
    labels level base expanded
  change (materializeUsing (typedAdjacency P) average k (typedCounts k) (typedLabels k) level).2≤
    budgetWith B (3*fee) fee (2*fee)
  simpa only [show 2*fee+fee=3*fee by omega,Nat.add_zero] using paid

private def closedCounts {m : ℕ} (k : Vector ℕ m) (stored : EncodedSequenceAccess.Value)
    (exactWords : stored=(ClosedNaturalVector.encode k).1) : CountAccess k := fun v =>
  let count := ClosedNaturalVector.read stored v
  (⟨count.1,by
    change (ClosedNaturalVector.read stored v).1=k[v.val]
    rw [exactWords,ClosedNaturalVector.read_value]⟩,count.2)

private def closedLabels {m : ℕ} (k : Vector ℕ m) : LabelBuilder k := fun labels =>
  let stored := ClosedCloneVector.encode labels
  (ClosedCloneVector.read stored.1,stored.2)

def materializeWithAdjacency {m : ℕ} (adjacent : Fin m → Fin m → Bool × ℕ) (adjacencySetup : ℕ)
    (average : Code) (k : Vector ℕ m) (level : ℕ) : Chain k × ℕ :=
  let counts := ClosedNaturalVector.encode k
  let result := materializeUsing adjacent average k
    (closedCounts k counts.1 rfl) (closedLabels k) level
  (result.1,adjacencySetup+counts.2+result.2)

private def cachedLabels {m : ℕ} (k : Vector ℕ m) : LabelBuilder k := fun labels =>
  let stored := closedLabels k labels
  let fields := Vector.ofFn stored.1
  (fun i => fields[i.val],stored.2)

private theorem cachedLabels_eq {m : ℕ} (k : Vector ℕ m) : @cachedLabels m k = @closedLabels m k := by
  funext N labels
  unfold cachedLabels
  dsimp only
  congr 1
  funext i
  simp only [Vector.getElem_ofFn]
  rfl

private def countWords {m : ℕ} {k : Vector ℕ m} (counts : CountAccess k) : Vector (ℕ × ℕ) m :=
  Vector.ofFn fun i => ((counts i).1.val,(counts i).2)

private def countAt {m : ℕ} {k : Vector ℕ m} (counts : CountAccess k) (stored : Vector (ℕ × ℕ) m)
    (fields : stored = countWords counts) : CountAccess k := fun i =>
  let word := stored[i.val]
  (⟨word.1,by
    change stored[i.val].1 = k[i.val]
    rw [fields,countWords,Vector.getElem_ofFn]
    exact (counts i).1.property⟩,word.2)

private theorem countAt_eq {m : ℕ} {k : Vector ℕ m} (counts : CountAccess k) :
    countAt counts (countWords counts) rfl = counts := by
  funext i
  simp only [countAt,countWords,Vector.getElem_ofFn]

private def materializeUsingCache {m : ℕ} (adjacent : Fin m → Fin m → Bool × ℕ)
    (average : Code) (k : Vector ℕ m) (counts : CountAccess k) (level : ℕ) : Chain k × ℕ :=
  let countTable := countWords counts
  let readCount := countAt counts countTable rfl
  -- A sparse expansion can use the original lookup immediately.
  let cellTable := if m ≤ k.toList.sum then
    some (Vector.ofFn fun i => Vector.ofFn (adjacent i)) else none
  let readCell : Fin m → Fin m → Bool × ℕ := fun i j =>
    match cellTable with
    | none => adjacent i j
    | some table => table[i.val][j.val]
  materializeUsing readCell average k readCount (cachedLabels k) level

private theorem materializeUsingCache_eq {m : ℕ} (adjacent : Fin m → Fin m → Bool × ℕ)
    (average : Code) (k : Vector ℕ m) (counts : CountAccess k) (level : ℕ) :
    materializeUsingCache adjacent average k counts level =
      materializeUsing adjacent average k counts (closedLabels k) level := by
  have cells : (fun i j : Fin m =>
      match (if m ≤ k.toList.sum then
        some (Vector.ofFn fun v => Vector.ofFn (adjacent v)) else none) with
      | none => adjacent i j
      | some table => table[i.val][j.val]) = adjacent := by
    funext i j
    by_cases dense : m ≤ k.toList.sum
    · simp only [ite_eq_left dense,Vector.getElem_ofFn]
    · simp only [ite_eq_right dense]
  unfold materializeUsingCache
  dsimp only
  rw [countAt_eq,cachedLabels_eq,cells]

private def materializeWithAdjacencyCached {m : ℕ} (adjacent : Fin m → Fin m → Bool × ℕ) (adjacencySetup : ℕ)
    (average : Code) (k : Vector ℕ m) (level : ℕ) : Chain k × ℕ :=
  let counts := ClosedNaturalVector.encode k
  let result := materializeUsingCache adjacent average k (closedCounts k counts.1 rfl) level
  (result.1,adjacencySetup+counts.2+result.2)

@[csimp] theorem materializeWithAdjacency_compiler_eq :
    @materializeWithAdjacency = @materializeWithAdjacencyCached := by
  funext m adjacent fee average k level
  simp only [materializeWithAdjacency,materializeWithAdjacencyCached,materializeUsingCache_eq]

def closedBudgetWithAdjacency {R : Type*} [Semiring R] (B packFee adjacencyFee : R) : R :=
  let countFee := ClosedNaturalVector.readBudget B
  let labelFee := ClosedCloneVector.readBudget B
  packFee+ClosedNaturalVector.encodeBudget B B+
    (budgetWith B (2*labelFee+countFee) countFee adjacencyFee+ClosedCloneVector.encodeBudget B)

theorem materializeWithAdjacency_value {m : ℕ} (P : Input m) (adjacent : Fin m → Fin m → Bool × ℕ)
    (adjacencySetup : ℕ) (sound : ∀ u v, (adjacent u v).1=P.adjacency[u.val][v.val])
    (average : Code) (k : Vector ℕ m) (level : ℕ) :
    (materializeWithAdjacency adjacent adjacencySetup average k level).1=materializeWith P average k level :=
  materializeUsing_value P adjacent sound average k _ _
    (fun labels i => ClosedCloneVector.read_value (ClosedCloneVector.encode labels).1 i) level

theorem materializeWithAdjacency_paid {m B packFee arcFee adjacencySetup : ℕ} (adjacent : Fin m → Fin m → Bool × ℕ)
    (setup : adjacencySetup ≤ packFee) (arcs : ∀ u v, (adjacent u v).2 ≤ arcFee)
    (average : Code) (k : Vector ℕ m) (level : ℕ)
    (base : m≤B) (expanded : (cloneList k).length≤B) :
    (materializeWithAdjacency adjacent adjacencySetup average k level).2 ≤ closedBudgetWithAdjacency B packFee arcFee := by
  have known (v : Fin m) : k[v.val]≤B := (count_le_clones k v).trans expanded
  have width (v : Fin m) : k[v.val].size≤B := (BinaryNaturalOperations.size_le_self _).trans (known v)
  have countsBuild : ClosedNaturalVector.encodeBudget m B ≤ ClosedNaturalVector.encodeBudget B B := by
    unfold ClosedNaturalVector.encodeBudget
    gcongr
  have countsRead (v : Fin m) : (closedCounts k (ClosedNaturalVector.encode k).1 rfl v).2≤
      ClosedNaturalVector.readBudget B := ClosedNaturalVector.read_paid k v base width
  have labelPaid {N : ℕ} (values : Vector (Clone k) N) (fit : N≤B) :
      (closedLabels k values).2≤ClosedCloneVector.encodeBudget B ∧
        ∀ i, ((closedLabels k values).1 i).2≤ClosedCloneVector.readBudget B :=
    ⟨ClosedCloneVector.encode_paid values base fit known,
      fun i => ClosedCloneVector.read_paid (ClosedCloneVector.encode values).1 base fit known i⟩
  exact Nat.add_le_add (Nat.add_le_add setup ((ClosedNaturalVector.encode_paid k width).trans countsBuild))
    (materializeUsing_paid adjacent arcs average k _ countsRead _ labelPaid level base expanded)

open Polynomial in
theorem closedBudgetWithAdjacency_eval (B packFee arcFee : Polynomial ℕ) (x : ℕ) :
    (closedBudgetWithAdjacency B packFee arcFee).eval x=
      closedBudgetWithAdjacency (B.eval x) (packFee.eval x) (arcFee.eval x) := by
  simp only [closedBudgetWithAdjacency,budgetWith,matrixBudget,incrementBudget,cellBudget,childCeiling,
    BinaryRawRational.budget,ClosedNaturalVector.encodeBudget_eval,ClosedNaturalVector.readBudget_eval,
    ClosedCloneVector.encodeBudget_eval,ClosedCloneVector.readBudget_eval,eval_add,eval_mul,eval_pow,eval_ofNat,eval_zero,eval_one]

theorem closedBudgetWithAdjacency_mono {B C p q r s : ℕ}
    (bound : B ≤ C) (packFee : p ≤ q) (arcFee : r ≤ s) :
    closedBudgetWithAdjacency B p r ≤ closedBudgetWithAdjacency C q s := by
  unfold closedBudgetWithAdjacency budgetWith matrixBudget incrementBudget childCeiling cellBudget BinaryRawRational.budget
    ClosedCloneVector.encodeBudget ClosedCloneVector.readBudget ClosedNaturalVector.encodeBudget ClosedNaturalVector.readBudget
  dsimp only
  gcongr

/-- Retain the adjacency, counts and clone coordinates once for the uniform-chain construction. -/
def materializeClosed {m : ℕ} (P : Input m) (average : Code) (k : Vector ℕ m) (level : ℕ) : Chain k × ℕ :=
  let adjacency := ClosedBooleanMatrix.encode P.adjacency
  materializeWithAdjacency (ClosedBooleanMatrix.read adjacency.1) adjacency.2 average k level

def closedBudget {R : Type*} [Semiring R] (B : R) : R :=
  closedBudgetWithAdjacency B (ClosedBooleanMatrix.encodeBudget B) (ClosedBooleanMatrix.readBudget B)

theorem materializeClosed_value {m : ℕ} (P : Input m) (average : Code) (k : Vector ℕ m) (level : ℕ) :
    (materializeClosed P average k level).1=materializeWith P average k level :=
  materializeWithAdjacency_value P _ _ (ClosedBooleanMatrix.read_value P.adjacency) average k level

theorem materializeClosed_paid {m B : ℕ} (P : Input m) (average : Code) (k : Vector ℕ m) (level : ℕ)
    (base : m≤B) (expanded : (cloneList k).length≤B) : (materializeClosed P average k level).2 ≤ closedBudget B := by
  have packed : ClosedBooleanMatrix.encodeBudget m ≤ ClosedBooleanMatrix.encodeBudget B := by
    unfold ClosedBooleanMatrix.encodeBudget
    gcongr
  have read : ClosedBooleanMatrix.readBudget m ≤ ClosedBooleanMatrix.readBudget B := by
    unfold ClosedBooleanMatrix.readBudget
    gcongr
  exact materializeWithAdjacency_paid _ ((ClosedBooleanMatrix.encode_paid P.adjacency).trans packed)
    (fun u v => (ClosedBooleanMatrix.read_paid P.adjacency u v).trans read) average k level base expanded

open Polynomial in
theorem closedBudget_eval (B : Polynomial ℕ) (x : ℕ) : (closedBudget B).eval x=closedBudget (B.eval x) := by
  simp only [closedBudget,closedBudgetWithAdjacency_eval,ClosedBooleanMatrix.encodeBudget_eval,ClosedBooleanMatrix.readBudget_eval]

theorem closedBudget_mono {B C : ℕ} (bound : B≤C) : closedBudget B≤closedBudget C := by
  apply closedBudgetWithAdjacency_mono bound
  · unfold ClosedBooleanMatrix.encodeBudget
    gcongr
  · unfold ClosedBooleanMatrix.readBudget
    gcongr

end DirectedFlowCutGap.BinaryUniformChainControl
