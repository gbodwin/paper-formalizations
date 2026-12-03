import DirectedFlowCutGap.MeasuredPathMembership
import Batteries.Data.Vector.Lemmas

/-! Compare retained threshold signatures by binary vertex comparisons and
remove duplicate signatures in the same first-occurrence order. -/
namespace DirectedFlowCutGap.MeasuredThresholdSignatures

open scoped BigOperators
open MeasuredPathMembership (sameVertex sameVertex_value sameVertex_charge vertexComparisonWork)

private def equal {n : Nat} : List (Fin n) → List (Fin n) → Bool × Nat
  | [],[] => (true,2)
  | u::us,v::vs =>
    let first := sameVertex u v
    if first.1 then
      let rest := equal us vs
      (rest.1,first.2+rest.2+4)
    else (false,first.2+4)
  | _,_ => (false,2)

private theorem equal_value {n : Nat} (a b : List (Fin n)) : (equal a b).1 = (a == b) := by
  induction a generalizing b with
  | nil => cases b <;> rfl
  | cons u us ih =>
    cases b with
    | nil => rfl
    | cons v vs =>
      apply Bool.eq_iff_iff.mpr
      rw [beq_iff_eq]
      by_cases same : u = v
      · subst v
        have yes := (sameVertex_value u u).mpr rfl
        simp [equal,yes,ih]
      · have no : ¬ (sameVertex u v).1 = true := fun yes => same ((sameVertex_value u v).mp yes)
        simp [equal,no,same]

private def comparison (n : Nat) : Nat := vertexComparisonWork n.size+4

private theorem equal_paid {n : Nat} (a b : List (Fin n)) :
    (equal a b).2 ≤ b.length*comparison n+2 := by
  induction b generalizing a with
  | nil => cases a <;> simp [equal]
  | cons v vs ih =>
    cases a with
    | nil =>
      simp only [equal,le_add_iff_nonneg_left,List.length_cons]
      exact Nat.zero_le _
    | cons u us =>
      have head := sameVertex_charge u v (Nat.size_le_size u.isLt.le) (Nat.size_le_size v.isLt.le)
      have rest := ih us
      simp only [equal,List.length_cons,Nat.add_mul,Nat.one_mul,comparison] at rest ⊢
      split <;> omega

private def remove {n : Nat} (key : List (Fin n)) :
    List (List (Fin n)) → List (List (Fin n)) × Nat
  | [] => ([],2)
  | sig::rest =>
    let same := equal sig key
    let filtered := remove key rest
    (if same.1 then filtered.1 else sig::filtered.1,same.2+filtered.2+4)

private theorem remove_value {n : Nat} (key : List (Fin n)) (rows : List (List (Fin n))) :
    (remove key rows).1 = rows.filter (fun sig => !(sig==key)) := by
  induction rows with
  | nil => rfl
  | cons row rows ih =>
    simp only [remove,equal_value,ih,List.filter_cons]
    cases (row == key) <;> simp

private theorem remove_paid {n : Nat} (key : List (Fin n)) (rows : List (List (Fin n))) :
    (remove key rows).2 ≤ rows.length*(key.length*comparison n+6)+2 := by
  induction rows with
  | nil => simp [remove]
  | cons row rows ih =>
    have check := equal_paid row key
    simp only [remove,List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

private def dedup {n : Nat} : Nat → List (List (Fin n)) → List (List (Fin n)) × Nat
  | 0,_ => ([],2)
  | _+1,[] => ([],2)
  | fuel+1,key::rows =>
    let filtered := remove key rows
    let tail := dedup fuel filtered.1
    (key::tail.1,filtered.2+tail.2+4)

private theorem dedup_value {n : Nat} (fuel : Nat) (rows : List (List (Fin n)))
    (enough : rows.length ≤ fuel) : (dedup fuel rows).1 = rows.eraseDups := by
  induction fuel generalizing rows with
  | zero =>
    cases rows with
    | nil => rfl
    | cons => simp at enough
  | succ fuel ih =>
    cases rows with
    | nil => rfl
    | cons key rest =>
      have fits : (remove key rest).1.length ≤ fuel := by
        rw [remove_value]
        exact (List.length_filter_le _ _).trans (Nat.le_of_succ_le_succ enough)
      rw [dedup]
      change key :: (dedup fuel (remove key rest).1).1 = _
      rw [ih _ fits,List.eraseDups_cons,remove_value]

def budget (n count width : Nat) : Nat := count*(count*(width*comparison n+6)+6)+2

private theorem dedup_paid {n : Nat} (fuel count width : Nat) (rows : List (List (Fin n)))
    (size : rows.length ≤ count) (fit : ∀ key ∈ rows, key.length ≤ width) :
    (dedup fuel rows).2 ≤ fuel*(count*(width*comparison n+6)+6)+2 := by
  induction fuel generalizing rows with
  | zero => simp [dedup]
  | succ fuel ih =>
    cases rows with
    | nil => simp [dedup]
    | cons key rest =>
      have shorter : rest.length ≤ count := (Nat.le_succ _).trans size
      have keep : (remove key rest).1.length ≤ count := by
        rw [remove_value]
        exact (List.length_filter_le _ _).trans shorter
      have tail := ih _ keep (by
        intro row included
        rw [remove_value] at included
        exact fit row (List.mem_cons_of_mem _ (List.mem_filter.mp included).1))
      have keyWidth := fit key List.mem_cons_self
      have filterCost : (remove key rest).2 ≤ count*(width*comparison n+6)+2 :=
        (remove_paid key rest).trans
          (Nat.add_le_add_right (Nat.mul_le_mul shorter
            (Nat.add_le_add_right (Nat.mul_le_mul_right _ keyWidth) 6)) 2)
      simp only [dedup,Nat.succ_mul]
      omega

/-- Use one pass of duplicate removal per input signature, preserving the
first occurrence of every distinct signature. -/
def unique {n : Nat} (rows : List (List (Fin n))) : List (List (Fin n)) × Nat :=
  dedup rows.length rows

theorem unique_value {n : Nat} (rows : List (List (Fin n))) :
    (unique rows).1 = rows.eraseDups :=
  dedup_value _ _ le_rfl

theorem unique_paid {n width : Nat} (rows : List (List (Fin n)))
    (widthFit : ∀ row ∈ rows, row.length ≤ width) :
    (unique rows).2 ≤ budget n rows.length width :=
  dedup_paid _ _ _ _ le_rfl widthFit

private def select {n : Nat} (predicate : Fin n → Bool) : List (Fin n) → List (Fin n) × Nat
  | [] => ([],1)
  | x::xs =>
    let tail := select predicate xs
    (if predicate x then x::tail.1 else tail.1,tail.2+5)

private theorem select_value {n : Nat} (predicate : Fin n → Bool) (xs : List (Fin n)) :
    (select predicate xs).1 = xs.filter predicate := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [select,ih,List.filter_cons]

private theorem select_paid {n : Nat} (predicate : Fin n → Bool) (xs : List (Fin n)) :
    (select predicate xs).2 ≤ 5*xs.length+1 := by
  induction xs with
  | nil => simp [select]
  | cons x xs ih => simp only [select,List.length_cons]; omega

private theorem filter_any {A : Type} (test : A → Bool) (xs : List A) :
    (!(xs.filter test).isEmpty) = xs.any test := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases h : test x <;> simp [List.any_cons,h,ih]

private def rowLists {n : Nat} (flag : Fin n → Fin n → Bool) :=
  Vector.ofFn fun s => select (flag s) (List.finRange n)

private def nonempty {n : Nat} (rows : Vector (List (Fin n) × Nat) n) : List (Fin n) × Nat :=
  select (fun s => !(rows.get s).1.isEmpty) (List.finRange n)

private def finish {n : Nat} (rows : Vector (List (Fin n) × Nat) n) :
    (Vector (List (Fin n)) n × List (List (Fin n))) × Nat :=
  let sources := nonempty rows
  let candidates := sources.1.map fun s => (rows.get s).1
  let keys := unique candidates
  ((rows.map Prod.fst,keys.1),(∑ s : Fin n,(rows.get s).2)+sources.2+candidates.length+keys.2+n+4)

def prepare {n : Nat} (flag : Fin n → Fin n → Bool) :
    (Vector (List (Fin n)) n × List (List (Fin n))) × Nat := finish (rowLists flag)

private def selectCharged {n : Nat} (predicate : Fin n → Bool × Nat) : List (Fin n) → List (Fin n) × Nat
  | [] => ([],1)
  | x::xs =>
    let tail := selectCharged predicate xs
    let observed := predicate x
    (if observed.1 then x::tail.1 else tail.1,tail.2+observed.2+5)

private theorem selectCharged_refines {n fee : Nat} (predicate : Fin n → Bool × Nat) (xs : List (Fin n))
    (paid : ∀ x ∈ xs, (predicate x).2 ≤ fee) :
    (selectCharged predicate xs).1 = (select (fun x => (predicate x).1) xs).1 ∧
      (selectCharged predicate xs).2 ≤ (select (fun x => (predicate x).1) xs).2+xs.length*fee := by
  induction xs with
  | nil => exact ⟨rfl,by simp only [selectCharged,select,List.length_nil,Nat.zero_mul,Nat.add_zero,le_rfl]⟩
  | cons x xs ih =>
    have read := paid x List.mem_cons_self
    obtain ⟨same,tail⟩ := ih (fun y member => paid y (List.mem_cons_of_mem _ member))
    simp only [selectCharged,select,same,List.length_cons,Nat.add_mul,Nat.one_mul,true_and]
    omega

/-- Read and charge each threshold flag once for the row being built. -/
def prepareCharged {n : Nat} (flag : Fin n → Fin n → Bool × Nat) :
    (Vector (List (Fin n)) n × List (List (Fin n))) × Nat :=
  finish (Vector.ofFn fun s => selectCharged (flag s) (List.finRange n))

private theorem finish_refines {n extra : Nat} (left right : Vector (List (Fin n) × Nat) n)
    (same : ∀ s : Fin n, (left.get s).1 = (right.get s).1)
    (paid : (∑ s : Fin n, (left.get s).2) ≤ (∑ s : Fin n, (right.get s).2)+extra) :
    (finish left).1 = (finish right).1 ∧ (finish left).2 ≤ (finish right).2+extra := by
  have getters : (fun s : Fin n => (left.get s).1) = fun s => (right.get s).1 := funext same
  have sources : nonempty left = nonempty right := by
    unfold nonempty
    have predicate : (fun s : Fin n => !(left.get s).1.isEmpty) = fun s => !(right.get s).1.isEmpty := by
      funext s
      rw [same s]
    rw [predicate]
  have rows : left.map Prod.fst = right.map Prod.fst := by
    apply Vector.ext
    intro i hi
    simpa only [Vector.getElem_map,Vector.get_eq_getElem] using same ⟨i,hi⟩
  simp only [finish,sources,getters,rows,true_and]
  omega

theorem prepareCharged_refines {n fee : Nat} (flag : Fin n → Fin n → Bool × Nat)
    (paid : ∀ s t, (flag s t).2 ≤ fee) :
    (prepareCharged flag).1 = (prepare (fun s t => (flag s t).1)).1 ∧
      (prepareCharged flag).2 ≤ (prepare (fun s t => (flag s t).1)).2+n*(n*fee) := by
  let left := Vector.ofFn fun s => selectCharged (flag s) (List.finRange n)
  let right := rowLists (fun s t => (flag s t).1)
  have each (s : Fin n) := selectCharged_refines (flag s) (List.finRange n) (fun t _ => paid s t)
  have same (s : Fin n) : (left.get s).1 = (right.get s).1 := by
    simpa only [left,right,rowLists,Vector.get_ofFn] using (each s).1
  have sum : (∑ s : Fin n, (left.get s).2) ≤ (∑ s : Fin n, (right.get s).2)+n*(n*fee) := by
    calc
      _ ≤ ∑ s : Fin n, ((right.get s).2+n*fee) := Finset.sum_le_sum (fun s _ => by
        simpa only [left,right,rowLists,Vector.get_ofFn,List.length_finRange] using (each s).2)
      _ = _ := by simp [Finset.sum_add_distrib]
  exact finish_refines left right same sum

theorem prepare_signatures {n : Nat} (flag : Fin n → Fin n → Bool) (s : Fin n) :
    (prepare flag).1.1.get s = (List.finRange n).filter (flag s) := by
  simp only [prepare,finish,rowLists,Vector.get_map,Vector.get_ofFn,select_value]

theorem prepare_groups {n : Nat} (flag : Fin n → Fin n → Bool) :
    (prepare flag).1.2 =
      (((List.finRange n).filter fun s => (List.finRange n).any (flag s)).map fun s =>
        (List.finRange n).filter (flag s)).eraseDups := by
  simp only [prepare,finish,nonempty,rowLists,select_value,unique_value,Vector.get_ofFn]
  have sources : (fun s => !((List.finRange n).filter (flag s)).isEmpty) =
      (fun s => (List.finRange n).any (flag s)) := by
    funext s
    exact filter_any (flag s) (List.finRange n)
  rw [sources]

theorem length_eraseDups_le {A : Type} [BEq A] (xs : List A) :
    xs.eraseDups.length ≤ xs.length := by
  cases xs with
  | nil => rfl
  | cons a rest =>
    rw [List.eraseDups_cons,List.length_cons,List.length_cons]
    exact Nat.succ_le_succ
      ((length_eraseDups_le (rest.filter fun b => !(b == a))).trans (List.length_filter_le _ _))
termination_by xs.length
decreasing_by exact Nat.lt_succ_iff.mpr (List.length_filter_le _ _)

theorem groupCount_le {n : Nat} (flag : Fin n → Fin n → Bool) :
    (prepare flag).1.2.length ≤ n := by
  rw [prepare_groups]
  apply (length_eraseDups_le _).trans
  rw [List.length_map]
  exact (List.length_filter_le _ _).trans_eq List.length_finRange

theorem groupWidth_le {n : Nat} (flag : Fin n → Fin n → Bool) {key : List (Fin n)}
    (found : key ∈ (prepare flag).1.2) : key.length ≤ n := by
  rw [prepare_groups,List.mem_eraseDups] at found
  obtain ⟨s,_,rfl⟩ := List.mem_map.mp found
  exact (List.length_filter_le _ _).trans_eq List.length_finRange

def prepareBudget (n : Nat) : Nat :=
  n*(5*n+1)+(5*n+1)+n+budget n n n+n+4

theorem prepareBudget_mono {n m : Nat} (vertices : n ≤ m) :
    prepareBudget n ≤ prepareBudget m := by
  have sizes := Nat.size_le_size vertices
  unfold prepareBudget budget comparison vertexComparisonWork
  gcongr

theorem prepare_paid {n : Nat} (flag : Fin n → Fin n → Bool) :
    (prepare flag).2 ≤ prepareBudget n := by
  let rows := rowLists flag
  let sources := nonempty rows
  let candidates := sources.1.map fun s => (rows.get s).1
  have sourceCount : candidates.length ≤ n := by
    simp only [candidates,sources,nonempty,List.length_map,select_value]
    exact (List.length_filter_le _ _).trans_eq List.length_finRange
  have width key (listed : key ∈ candidates) : key.length ≤ n := by
    obtain ⟨s,_,rfl⟩ := List.mem_map.mp listed
    simp only [rows,rowLists,Vector.get_ofFn,select_value]
    exact (List.length_filter_le _ _).trans_eq List.length_finRange
  have dedup : (unique candidates).2 ≤ budget n n n :=
    (unique_paid candidates width).trans (by unfold budget; gcongr)
  have scans : (∑ s : Fin n,(rows.get s).2) ≤ n*(5*n+1) := by
    have each (s : Fin n) : (rows.get s).2 ≤ 5*n+1 := by
      simpa only [rows,rowLists,Vector.get_ofFn,List.length_finRange] using
        select_paid (flag s) (List.finRange n)
    exact (Finset.sum_le_sum fun s _ => each s).trans_eq (by simp)
  have members : sources.2 ≤ 5*n+1 := by
    simpa only [sources,nonempty,List.length_finRange] using
      select_paid (fun s => !(rows.get s).1.isEmpty) (List.finRange n)
  exact Nat.add_le_add_right (Nat.add_le_add_right
    (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add scans members) sourceCount) dedup) n) 4

private def membersFrom {n : Nat} (rows : Vector (List (Fin n)) n) (key : List (Fin n)) :
    List (Fin n) → List (Fin n) × Nat
  | [] => ([],1)
  | s::ss =>
    let test := equal (rows.get s) key
    let rest := membersFrom rows key ss
    (if test.1 then s::rest.1 else rest.1,test.2+rest.2+5)

private theorem membersFrom_value {n : Nat} (rows : Vector (List (Fin n)) n) (key : List (Fin n))
    (selected : List (Fin n)) :
    (membersFrom rows key selected).1 = selected.filter (fun s => rows.get s == key) := by
  induction selected with
  | nil => rfl
  | cons s ss ih => simp only [membersFrom,equal_value,ih,List.filter_cons]

private theorem membersFrom_paid {n : Nat} (rows : Vector (List (Fin n)) n) (key : List (Fin n))
    (selected : List (Fin n)) :
    (membersFrom rows key selected).2 ≤ selected.length*(key.length*comparison n+7)+1 := by
  induction selected with
  | nil => simp [membersFrom]
  | cons s ss ih =>
    have check := equal_paid (rows.get s) key
    simp only [membersFrom,List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

def members {n : Nat} (rows : Vector (List (Fin n)) n) (key : List (Fin n)) : List (Fin n) × Nat :=
  membersFrom rows key (List.finRange n)

theorem members_value {n : Nat} (rows : Vector (List (Fin n)) n) (key : List (Fin n)) :
    (members rows key).1 = (List.finRange n).filter (fun s => rows.get s == key) :=
  membersFrom_value rows key _

def membersBudget (n width : Nat) : Nat := n*(width*comparison n+7)+1

theorem membersBudget_mono {n m width limit : Nat} (vertices : n ≤ m) (fits : width ≤ limit) :
    membersBudget n width ≤ membersBudget m limit := by
  have sizes := Nat.size_le_size vertices
  unfold membersBudget comparison vertexComparisonWork
  gcongr

theorem members_paid {n width : Nat} (rows : Vector (List (Fin n)) n) (key : List (Fin n))
    (fit : key.length ≤ width) :
    (members rows key).2 ≤ membersBudget n width := by
  unfold members membersBudget
  exact (membersFrom_paid rows key _).trans (by rw [List.length_finRange]; gcongr)

theorem members_count {n : Nat} (rows : Vector (List (Fin n)) n) (key : List (Fin n)) :
    (members rows key).1.length ≤ n := by
  rw [members_value]
  exact (List.length_filter_le _ _).trans_eq List.length_finRange

end DirectedFlowCutGap.MeasuredThresholdSignatures
