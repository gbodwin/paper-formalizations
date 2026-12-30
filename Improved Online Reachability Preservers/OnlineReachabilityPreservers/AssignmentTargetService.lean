import OnlineReachabilityPreservers.AssignmentTargetCount

/-! Independent provision for copying and counting the target diagonal,
including when a source query calls the transposed service. -/
namespace OnlineReachabilityPreservers.AssignmentController
open OfflineNativeDecision (Word rows Arc)
open OfflineController (graphWord)
open AssignmentTrial (units fields)
open StateTransition Turing Polynomial
variable {n : ℕ}
noncomputable section

structure Counted (s g d i out : Word) (time : ℕ) where
  readTargets : TM2OutputsInTime Counter.machine s (some (units (fields s/2))) (s.length+1)
  inner : ℕ
  request : Indexed (sinkService s) (some s) g d i out inner
  paid : s.length+1 + 32*(s.length+1) + inner ≤ time

def countedClock := C 33*(X+C 1) + indexClock sinkClock

theorem countedUnique (s : Word) : Functional (Counted s) := by
  intro g d i a b t u r q
  exact indexedUnique (sinkUnique s) (some s) r.request q.request

theorem Counted.charge {s g d i out : Word} {time : ℕ} (run : Counted s g d i out time) :
    let r := run.request
    s.length+1 + r.a + 10*(NativeIndexQuota.input r.base i.length).length +
      32*(s.length+g.length+d.length+i.length+r.base+r.q+1) + r.b ≤ time := by
  dsimp only
  have := run.paid
  have := run.request.paid
  omega

def countedSinkRun (G : List (Arc n)) (S : List (Fin n)) (i : ℕ) (d : Arc n) (simple : S.Nodup) :
    Counted (rows (diagonal S)) (graphWord G) (pair d) (units i)
      (pathWord (indexedSinkPath G.toFinset S.toFinset i d))
      (countedClock.eval (targetSize G S d i)) := by
  refine ⟨Counter.native S,_,indexedSinkRun G S i d simple,?_⟩
  rw [countedClock,eval_add,eval_mul,eval_C,eval_add,eval_X,eval_C]
  apply Nat.add_le_add_right
  unfold targetSize
  omega

def countedSourceRun (G : List (Arc n)) (S : List (Fin n)) (i : ℕ) (d : Arc n) (simple : S.Nodup) :
    let s := rows (diagonal S)
    Source (Counted s) (graphWord G) s (pair d) (units i)
      (pathWord (indexedSourcePath G.toFinset S.toFinset i d))
      ((reverseClock countedClock).eval (targetSize G S d i)) := by
  dsimp only
  rw [indexedSourcePath,← reverseArcList_toFinset]
  apply sourceOf (clock := countedClock) (countedSinkRun _ S i _ simple)
  rw [indexedSinkPath]
  exact (liftPath_length_le _ _ _).trans_eq (Fintype.card_fin _)

end
end OnlineReachabilityPreservers.AssignmentController
