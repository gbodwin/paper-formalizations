import OnlineReachabilityPreservers.AssignmentControlCall
namespace OnlineReachabilityPreservers.AssignmentController
open OfflineNativeDecision (Symbol Word flag token rows Arc rows_length)
open OfflineController (graphWord graph_length rows_eq graph_eq monoClock)
open AssignmentTrial (units fields fields_rows)
open StateTransition Turing Polynomial
variable {n : ℕ}
noncomputable section

open Finset
def Ordered (Q : List (Arc n)) := Q.Pairwise fun a b => toLex a < toLex b
theorem Ordered.simple {Q : List (Arc n)} (o : Ordered Q) : Q.Nodup :=
  List.Pairwise.imp (fun {_ _} h eq => (ne_of_lt h) (congrArg toLex eq)) o

def remove (Q : List (Arc n)) (e : Arc n) := Q.filter fun a => decide (e ≠ a)
theorem erased (Q : List (Arc n)) (e : Arc n) :
    (remove Q e).toFinset = Q.toFinset.erase e := by
  ext x
  simp [remove,and_comm,ne_comm]

theorem first {G H Q : List (Arc n)} {p F : ℕ} (o : Ordered Q) :
    Q.find? (test G H p F) = expensive (rule G) p F H.toFinset Q.toFinset := by
  let pred := test G H p F
  let S := (Q.toFinset.filter fun e => F < p*AssignmentTrial.delta G H e).image toLex
  change Q.find? pred = (least? S).map ofLex
  have mem (e : Arc n) : toLex e ∈ S ↔ e ∈ Q ∧ pred e = true := by
    simp [S,pred,test]
  cases pick : Q.find? pred with
  | none =>
    have nil : S = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      obtain ⟨e,b⟩ := (mem (ofLex x)).mp (by simpa using hx)
      exact List.find?_eq_none.mp pick _ e b
    rw [least?_eq_none.mpr nil]
    rfl
  | some e =>
    have here := (mem e).mpr ⟨List.mem_of_find?_eq_some pick,List.find?_some pick⟩
    obtain ⟨x,hx⟩ := least?_some (show S.Nonempty from ⟨_,here⟩)
    have right := least?_le hx here
    have hx' := (mem (ofLex x)).mp (by simpa using least?_mem hx)
    obtain ⟨_,before,after,shape,missed⟩ := List.find?_eq_some_iff_append.mp pick
    have lower : toLex e ≤ x := by
      rw [shape,List.mem_append,List.mem_cons] at hx'
      rcases hx' with ⟨prior|eq|later,b⟩
      · have contra := missed _ prior; simp [b] at contra
      · rw [← eq]; exact le_rfl
      · rw [shape] at o
        have sorted := (List.pairwise_append.mp o).2.1
        exact le_of_lt ((List.pairwise_cons.mp sorted).1 _ later)
    rw [hx,le_antisymm right lower]
    rfl

def result (G H Q : List (Arc n)) (e : Arc n) : Hit :=
  ⟨pair e,rows (remove Q e),rows (AssignmentTrial.updated G H e),pathWord (rule G H.toFinset e)⟩

def scanCost (x q : ℕ) := q*(pass.eval x+charge.eval x)+1

def scanList {x p F : ℕ} {G H : List (Arc n)} (lim : Limits G p F x)
    (unique : H.Nodup) (Q : List (Arc n)) (simple : Q.Nodup) :
    Scan (graphWord G) (rows H) (units p) (units (2*F)) (rows Q)
      ((Q.find? (test G H p F)).map (result G H Q)) (scanCost x Q.length) := by
  induction Q with
  | nil => exact .empty (by simp [scanCost])
  | cons e Q ih =>
    obtain ⟨live,head⟩ := parse e Q
    have size := (few _ simple).trans (Nat.mul_le_mul lim.vertices lim.vertices)
    have paid := small (roomRows lim.vertices (e::Q) (by omega))
    have call := invoke lim unique e
    obtain ⟨fresh,nodup⟩ := List.nodup_cons.mp simple
    rw [List.find?_cons]
    cases hit : test G H p F e <;> rw [hit] at call
    · have same : ((Q.find? (test G H p F)).map (result G H (e::Q))) =
          ((Q.find? (test G H p F)).map (result G H Q)).map (putBack (pair e)) := by
        cases z : Q.find? (test G H p F) with
        | none => rfl
        | some a =>
          have diff : a ≠ e := fun eq => fresh (eq ▸ List.mem_of_find?_eq_some z)
          simp [result,putBack,remove,diff,row_data]
      simp only [same]
      refine .skip live head call (ih nodup) ?_
      rw [scanCost,scanCost,List.length_cons,Nat.succ_mul]
      omega
    · have rem : remove (e::Q) e = Q := by
        simp only [remove,List.filter_cons,ne_eq,not_true_eq_false,decide_false,Bool.false_eq_true,ite_false]
        exact List.filter_eq_self.mpr fun a ha => decide_eq_true (fun eq => fresh (eq.symm ▸ ha))
      simp only [Option.map_some,result,rem]
      refine .take live head call ?_
      rw [scanCost,List.length_cons,Nat.succ_mul]
      omega

def scanBound : Polynomial ℕ := X*X*(pass+charge)+C 1

def scanRun {x p F : ℕ} {G H Q : List (Arc n)} (lim : Limits G p F x)
    (unique : H.Nodup) (o : Ordered Q) :
    Scan (graphWord G) (rows H) (units p) (units (2*F)) (rows Q)
      ((expensive (rule G) p F H.toFinset Q.toFinset).map (result G H Q)) (scanCost x Q.length) := by
  rw [← first o]
  exact scanList lim unique Q o.simple

theorem scan_le {Q : List (Arc n)} {x : ℕ} (hn : n ≤ x) (o : Ordered Q) :
    scanCost x Q.length ≤ scanBound.eval x := by
  have := (few Q o.simple).trans (Nat.mul_le_mul hn hn)
  simp only [scanBound,scanCost,eval_add,eval_mul,eval_X,eval_C]
  gcongr

end
end OnlineReachabilityPreservers.AssignmentController
