import OnlineReachabilityPreservers.AssignmentControlProgram
/-! The controller has unique observable results for arbitrary raw words.
The cost indices may vary. Neither the budget nor the answer can be chosen
by the witness to a run. -/
namespace OnlineReachabilityPreservers.AssignmentController
open OfflineNativeDecision (Symbol Word flag token rows Arc rows_length)
open OfflineController (graphWord graph_length rows_eq graph_eq monoClock)
open AssignmentTrial (units fields fields_rows)
open StateTransition Turing Polynomial
variable {n : ℕ}
noncomputable section

section
variable {A : Type} {step : A → Option A} {x y z : A} {s t : ℕ}

theorem stop_le (a : EvalsToInTime step x (some y) s) (b : EvalsToInTime step x (some z) t)
    (halt : step y = none) (le : a.steps ≤ b.steps) : y = z := by
  obtain ⟨k,eq⟩ := Nat.exists_eq_add_of_le le
  have endRun := b.evals_in_steps
  rw [eq,Nat.add_comm,Function.iterate_add_apply,a.evals_in_steps] at endRun
  cases k with
  | zero => exact Option.some.inj endRun
  | succ k =>
    rw [Function.iterate_succ_apply] at endRun
    have stuck : (flip bind step : Option A → Option A) (some y) = none := halt
    rw [stuck,Function.iterate_fixed (show (flip bind step : Option A → Option A) none = none from rfl)] at endRun
    contradiction

theorem stop_eq (a : EvalsToInTime step x (some y) s) (b : EvalsToInTime step x (some z) t)
    (left : step y = none) (right : step z = none) : y = z := by
  rcases le_total a.steps b.steps with le|le
  · exact stop_le a b left le
  · exact (stop_le b a right le).symm
end

variable {g h p f d q e j j' a a' k z z' r r' b b' : Word} {u v : ℕ}

theorem Call.unique {x y : Bool} (one : Call g h p f e x j a u) (two : Call g h p f e y j' a' v) :
    x = y ∧ j = j' ∧ a = a' := by
  have eq := stop_eq one.run two.run rfl rfl
  have paid : one.last.answer = two.last.answer :=
    congrArg (fun s => s.stk (AssignmentTrial.a 7)) eq
  have bought : one.last.work 8 = two.last.work 8 :=
    congrArg (fun s => s.stk (AssignmentTrial.child 8)) eq
  have path : one.last.work 35 = two.last.work 35 :=
    congrArg (fun s => s.stk (AssignmentTrial.child 35)) eq
  rw [one.accepted,two.accepted] at paid
  exact ⟨by simpa [flag,token] using paid,one.purchase.symm.trans (bought.trans two.purchase),
    one.selected.symm.trans (path.trans two.selected)⟩

theorem Scan.unique {x y : Option Hit} (left : Scan g h p f q x u) (right : Scan g h p f q y v) :
    x = y := by
  induction left generalizing y v with
  | empty => cases right with
    | empty => rfl
    | take h | skip h => exact (h rfl).elim
  | take live head call pay =>
    cases right with
    | empty => exact (live rfl).elim
    | take _ other test _ =>
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (head.symm.trans other)
      obtain ⟨_,rfl,rfl⟩ := call.unique test
      rfl
    | skip _ other test _ _ =>
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (head.symm.trans other)
      exact (Bool.noConfusion (call.unique test).1)
  | skip live head call tail pay ih =>
    cases right with
    | empty => exact (live rfl).elim
    | take _ other test _ =>
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (head.symm.trans other)
      exact (Bool.noConfusion (call.unique test).1)
    | skip _ other _ next _ =>
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (head.symm.trans other)
      rw [ih next]

theorem Phase.unique (left : Phase g p f d k h q z r a u) (right : Phase g p f d k h q z' r' a' v) :
    z = z' ∧ r = r' ∧ a = a' := by
  induction left generalizing z' r' a' v with
  | freeze done test _ =>
    cases right with
    | freeze _ test' _ => exact ⟨rfl,rfl,(test.unique test').2.2⟩
    | buy scan _ _ =>
      rcases done with ⟨eq,_⟩|no
      · contradiction
      · cases no with | intro noneRun => cases noneRun.unique scan
  | buy scan tail pay ih =>
    cases right with
    | freeze done _ _ =>
      rcases done with ⟨eq,_⟩|no
      · contradiction
      · cases no with | intro noneRun => cases noneRun.unique scan
    | buy scan' next _ =>
      obtain rfl := Option.some.inj (scan.unique scan')
      obtain ⟨rfl,rfl,rfl⟩ := ih next
      exact ⟨rfl,rfl,rfl⟩

theorem Search.unique (left : Search g p d q k f b a u) (right : Search g p d q k f b' a' v) :
    b = b' ∧ a = a' := by
  induction left generalizing b' a' v with
  | stop run done _ =>
    cases right with
    | stop run' _ _ => exact ⟨rfl,(run.unique run').2.2⟩
    | again run' bad _ _ =>
      obtain ⟨rfl,rfl,rfl⟩ := run.unique run'
      exact (bad (done.resolve_right (by simp))).elim
  | again run bad tail pay ih =>
    cases right with
    | stop run' done _ =>
      obtain ⟨rfl,rfl,rfl⟩ := run.unique run'
      exact (bad (done.resolve_right (by simp))).elim
    | again _ _ next _ => exact ih next

end
end OnlineReachabilityPreservers.AssignmentController
