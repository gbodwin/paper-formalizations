import DirectedFlowCutGap.MachineSnapshots
import DirectedFlowCutGap.CachedBinaryAttempt

/-! Collect the actual cache states using the binary driver step. Freezing
each state retains every live and unreachable cell as well as the stack.
This does not describe array capacity or allocator headers. -/
namespace DirectedFlowCutGap.CachedSnapshots
open ImmutableReferenceSimulation (Program BitState)
open CachedReferenceExecution (FastState FastAttempt FastResult execute attempt_eq)
open MachineSnapshots (capture size budget)
variable {C : ℕ}

def collect (p : Program C) : ℕ → FastState C → List (FastState C)
  | 0, s => [s]
  | n+1, s => s :: match (CachedBinaryAttempt.attempt p s).1 with
    | .stopped _ _ => []
    | .completed r => collect p n r.state

theorem frozen (p : Program C) (n : ℕ) (s : FastState C) :
    (collect p n s).map FastState.freeze = capture p n s.freeze := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [collect,capture,CachedBinaryAttempt.value_eq,← attempt_eq]
    cases CachedReferenceExecution.attempt p s with
    | stopped => rfl
    | completed r =>
      change s.freeze :: (collect p n r.state).map FastState.freeze =
        s.freeze :: capture p n r.state.freeze
      rw [ih]

theorem terminal {p : Program C} {n q : ℕ} {s : FastState C} {out : FastState C × ℕ}
    (done : execute p n s q = some out) :
    (collect p n s).getLast? = some out.1 ∧ (collect p n s).length ≤ n := by
  induction n generalizing s q with
  | zero => cases done
  | succ n ih =>
    rw [execute] at done
    rw [collect,CachedBinaryAttempt.value_eq]
    cases h : CachedReferenceExecution.attempt p s with
    | stopped u cost =>
      rw [h] at done
      cases done
      have same := CachedReferenceExecution.stopped_state p h
      subst u
      exact ⟨rfl,Nat.succ_le_succ (Nat.zero_le _)⟩
    | completed r =>
      rw [h] at done
      obtain ⟨last,len⟩ := ih done
      change (s :: collect p n r.state).getLast? = _ ∧ (s :: collect p n r.state).length ≤ _
      refine ⟨?_,Nat.succ_le_succ len⟩
      cases g : collect p n r.state with
      | nil => simp [g] at last
      | cons a l => rw [g] at last; exact last

def footprint (s : FastState C) := size s.freeze

theorem storage {p : Program C} {s : FastState C} {h b : ℕ} (n : ℕ)
    (ok : s.freeze.Bounded h b) :
    ((collect p n s).map footprint).sum ≤ budget C h b n := by
  have bound := (MachineSnapshots.all_states (p:=p) n ok).2
  rw [← frozen,List.map_map] at bound
  exact bound

end DirectedFlowCutGap.CachedSnapshots
