import OnlineReachabilityPreservers.AssignmentControlProgram
/-! Verify the transfer allowance, including output copies and clearing
every tape of each invoked native trial on its actual terminating frame. -/
namespace OnlineReachabilityPreservers.AssignmentController
open OfflineNativeDecision (Symbol Word flag token rows Arc rows_length)
open OfflineController (graphWord graph_length rows_eq graph_eq monoClock)
open AssignmentTrial (units fields fields_rows)
open StateTransition Turing Polynomial
variable {n : ℕ}
noncomputable section

open AssignmentTrial (Frame tapes Port worker machine)
theorem parsed (w : Word) : (readField w).1.length+(readField w).2.length = w.length := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    rw [readField]
    split
    · simp [Nat.add_comm]
    · simp only [List.length_cons]; omega

theorem loaded (g h p f e : Word) (i : Port) :
    (tapes (loadTrial g h p f e) i).length ≤ g.length+h.length+p.length+f.length+e.length := by
  have := parsed e
  cases i with
  | inl j =>
    simp only [tapes,loadTrial]
    split_ifs <;> first | exact Nat.zero_le _ | omega
  | inr j =>
    fin_cases j <;> change List.length _ ≤ _ <;>
      simp [tapes,loadTrial] <;> omega

theorem Call.cleanup {g h p f e j a : Word} {b : Bool} {t : ℕ}
    (call : Call g h p f e b j a t) :
    sweep g+sweep h+sweep p+sweep f+sweep e+call.run.steps+
      (∑ i : Port, sweep (tapes call.last i)) ≤ t := by
  have per (i : Port) : sweep (tapes call.last i) ≤
      sweep g+sweep h+sweep p+sweep f+sweep e+
        8*(steinerFinTM2PushBound (machine worker)*call.ticks+1) := by
    have grow := steinerFinTM2FrameLength_le (machine worker) call.run i
    change (tapes call.last i).length ≤ (tapes (loadTrial g h p f e) i).length + _ at grow
    have := loaded g h p f e i
    unfold sweep
    omega
  have tot := Finset.sum_le_sum (s := Finset.univ) (fun i _ => per i)
  rw [Finset.sum_const,smul_eq_mul,Finset.card_univ,show Fintype.card Port = 102 by
    simp [Port]] at tot
  exact (Nat.add_le_add (Nat.add_le_add_left call.run.steps_le_m _) tot).trans call.paid

end
end OnlineReachabilityPreservers.AssignmentController
