import OnlineReachabilityPreservers.AssignmentControlScan
namespace OnlineReachabilityPreservers.AssignmentController
open OfflineNativeDecision (Symbol Word flag token rows Arc rows_length)
open OfflineController (graphWord graph_length rows_eq graph_eq monoClock)
open AssignmentTrial (units fields fields_rows)
open StateTransition Turing Polynomial
variable {n : ℕ}
noncomputable section

def roundCost : Polynomial ℕ := C 1 + scanBound + charge + pass + pass
def phaseBound : Polynomial ℕ := (X+C 1)*roundCost

structure PhaseRun (x p F k : ℕ) (G H Q : List (Arc n)) (d : Arc n) (T : List (Arc n)) where
  bought : List (Arc n)
  simple : bought.Nodup
  same : bought.toFinset = runRule (rule G) H.toFinset T
  short : T.length ≤ k
  run : Phase (graphWord G) (units p) (units (2*F)) (pair d) (units k) (rows H) (rows Q)
    (units (k-T.length)) (rows bought)
    (pathWord (assignedPath (rule G) H.toFinset T d)) ((k+1)*roundCost.eval x)

def phaseRun {x p F : ℕ} {G H Q : List (Arc n)} (lim : Limits G p F x)
    (unique : H.Nodup) (o : Ordered Q) (d : Arc n) (k : ℕ) :
    PhaseRun x p F k G H Q d (expensiveTrace (rule G) p F k H.toFinset Q.toFinset) := by
  induction k generalizing H Q with
  | zero =>
    rw [expensiveTrace.eq_1]
    refine ⟨H,unique,rfl,le_rfl,?_⟩
    refine .freeze (.inl ⟨rfl,rfl⟩) (invoke lim unique d) ?_
    simp only [roundCost,eval_add,eval_C]
    omega
  | succ k ih =>
    have run := scanRun lim unique o
    have cost := scan_le lim.vertices o
    rw [expensiveTrace.eq_2]
    cases hit : expensive (rule G) p F H.toFinset Q.toFinset with
    | none =>
      rw [hit] at run
      refine ⟨H,unique,rfl,Nat.zero_le _,?_⟩
      refine .freeze (.inr ⟨run⟩) (invoke lim unique d) ?_
      apply le_trans _ (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
      simp only [roundCost,eval_add,eval_C]
      omega
    | some e =>
      rw [hit] at run
      let J := AssignmentTrial.updated G H e
      let R := remove Q e
      have updated : J.Nodup ∧ J.toFinset = H.toFinset ∪ pathArcs (rule G H.toFinset e) :=
        steinerUnaryPriorityForwardUpdated_spec G H e.1 e.2 unique
      have next : Ordered R := List.Pairwise.filter _ o
      let T := expensiveTrace (rule G) p F k J.toFinset R.toFinset
      have tail := ih updated.1 next
      change PhaseRun _ _ _ _ _ _ _ _ (e :: expensiveTrace (rule G) p F k
        (H.toFinset ∪ pathArcs (rule G H.toFinset e)) (Q.toFinset.erase e))
      rw [← updated.2,← erased]
      refine ⟨tail.bought,tail.simple,?_,Nat.succ_le_succ tail.short,?_⟩
      · rw [tail.same,updated.2]
        rfl
      · change Phase _ _ _ _ _ _ _ (units ((k+1)-(T.length+1))) _
          (pathWord (assignedPath (rule G) H.toFinset (e::T) d)) _
        rw [Nat.succ_sub_succ_eq_sub,assignedPath.eq_2,← updated.2,apply_ite pathWord]
        simp only [← pair_inj e d]
        refine .buy (hit := result G H Q e) run tail.run ?_
        have firstCost := small (roomPair lim.vertices d)
        have secondCost := small (roomPair lim.vertices e)
        change 1+scanCost x Q.length+sweep (pair d)+sweep (pair e)+(k+1)*roundCost.eval x ≤ _
        rw [Nat.succ_mul (k+1)]
        have left : 1+scanCost x Q.length+sweep (pair d)+sweep (pair e) ≤ roundCost.eval x := by
          simp only [roundCost,eval_add,eval_C]; omega
        omega

def checkBound : Polynomial ℕ := pass + pass + pass
def attemptBound := phaseBound + checkBound

structure Attempt (x p F : ℕ) (G Q : List (Arc n)) (d : Arc n) where
  H : List (Arc n)
  r : Word
  run : Phase (graphWord G) (units p) (units (2*F)) (pair d) (units p) [] (rows Q)
    r (rows H) (pathWord (knownBudgetPath (rule G) Q.toFinset p F d)) ((p+1)*roundCost.eval x)
  verdict : certified r (rows H) (units (2*F)) ↔ KnownBudgetCertified (rule G) Q.toFinset p F
  paid : (p+1)*roundCost.eval x + checkCost (units p) (rows H) (units (2*F)) ≤ attemptBound.eval x

def attempt {x p F : ℕ} {G Q : List (Arc n)} (lim : Limits G p F x)
    (o : Ordered Q) (d : Arc n) : Attempt x p F G Q d := by
  have plan := phaseRun lim List.nodup_nil o d p
  rw [List.toFinset_nil] at plan
  let T := expensiveTrace (rule G) p F p ∅ Q.toFinset
  refine ⟨plan.bought,units (p-T.length),plan.run,?_,?_⟩
  · have size := List.toFinset_card_of_nodup plan.simple
    rw [plan.same] at size
    unfold certified
    change (runRule (rule G) ∅ T).card = plan.bought.length at size
    rw [fields_rows,units,units,List.length_replicate,← size]
    change (_ ∧ _) ↔ T.length < p ∧ (runRule (rule G) ∅ T).card ≤ F
    simp only [List.replicate_eq_nil_iff,ne_eq]
    omega
  · obtain ⟨_,b,c,y,_⟩ := fieldBounds lim plan.simple d
    have cap : (p+1)*roundCost.eval x ≤ (x+1)*roundCost.eval x := Nat.mul_le_mul_right (roundCost.eval x) (Nat.succ_le_succ lim.quota)
    have := small b; have := small c; have := small y
    simp only [attemptBound,phaseBound,checkBound,eval_add,eval_mul,eval_C,eval_X,checkCost]
    omega

end
end OnlineReachabilityPreservers.AssignmentController
