import OnlineReachabilityPreservers.OfflineSccClock

/-! Composition independent of the private layouts of the two SCC machines. -/
namespace OnlineReachabilityPreservers.OfflineScc
open OfflineNativeDecision (Symbol Word flag token rows bits Arc)
open StateTransition Turing Turing.TM2.Stmt
open StackMachineTag (Program)

open OfflineController (Port greedy divider graphWord queue)
variable (A : Prepare) (B : Lift)
variable {n : ℕ}

open OfflineController (result)
open Polynomial

abbrev PrepRun (raw requests : Word) (x : Left) (ticks : ℕ) :=
  EvalsToInTime (TM2.step A.code) ⟨some A.entry,A.init,inputs raw requests⟩
    (some ⟨none,A.init,x⟩) ticks
abbrev LiftRun (raw keys : Word) (z : Right) (ticks : ℕ) :=
  EvalsToInTime (TM2.step B.code) ⟨some B.entry,B.init,keysInput raw keys⟩
    (some ⟨none,B.init,z⟩) ticks

noncomputable section

def combined (pre post : Polynomial ℕ) (G D K P C R : List (Arc n))
    (kg : K.length ≤ G.length) (pd : P.length = D.length)
    (cc : C.length ≤ 2*n) (rh : R.length ≤ (result K P).length)
    (x : Left) (z : Right)
    (prep : PrepRun A (rawGraph G) (rows D) x (pre.eval ((rawGraph G).length+(rows D).length)))
    (graph : x 64 = graphWord K) (pairs : x 63 = rows P) (original : x 53 = (graphWord G).reverse)
    (liftRun : LiftRun B (rawGraph G) (queue (result K P)) z
      (post.eval ((rawGraph G).length+(rows (result K P)).length)))
    (hc : z 42 = rows C) (hr : z 64 = rows R) :
    TM2OutputsInTime (machine A B) (input G D)
      (some (rows (if D.isEmpty then [] else C++R)))
      ((cleanedClock A B (outerClock pre post)).eval (input G D).length) := by
  by_cases empty : D = []
  · subst D
    let t := box (initial (input G [])) blank blank [] []
    apply cleanup A B (input G []) [] t rfl (outerClock pre post)
    rw [init_state]
    have run := skip A B G
    refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
    simp only [outerClock,eval_add,eval_C]
    omega
  have active : D.isEmpty = false := by simpa using empty
  rw [active]
  let y := readyToPrune x
  let H := result K P
  let t := afterCore y
  let final := box t blank (leftover z) [] (rows (C++R))
  have pack := loadRun A B G D empty
  have prepStage := mount_u A B blank blank prep
  have coreFrame := prepareCore A B x K P graph pairs
  have delete := pruneRun A B y K P
  have liftFrame := prepareLift A B y G H original
  have expand := mount_w A B t blank liftRun
  have finish := collect A B t z C R hc hr
  have all := chain (chain (chain (chain (chain (chain pack prepStage) coreFrame) delete)
    liftFrame) expand) finish
  apply cleanup A B (input G D) (rows (C++R)) final rfl (outerClock pre post)
  rw [init_state]
  exact ⟨all.toEvalsTo,all.steps_le_m.trans (clock_bound pre post G D K P C R kg pd cc rh)⟩

end

end OnlineReachabilityPreservers.OfflineScc
