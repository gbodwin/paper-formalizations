import OnlineReachabilityPreservers.AssignmentControlDeterministic

/-! Read the entire endpoint word before computing the initial quota.
The finite control tracks the parity of the number of field terminators. -/
namespace OnlineReachabilityPreservers.AssignmentController.Counter
open OfflineNativeDecision (Symbol Word flag token rows Arc)
open AssignmentTrial (units fields)
open StateTransition Turing Turing.TM2.Stmt
noncomputable section

abbrev Code := StackMachineTag.Program (Fin 2) Symbol Bool (Option Symbol)
def jump (b : Bool) : Code := load (fun _ => none) (goto fun _ => b)
def program (b : Bool) : Code :=
  pop 0 (fun _ x => x) <| branch Option.isSome
    (branch (fun x => decide (x = some (token none)))
      (if b then push 1 (fun _ => flag true) (jump false) else jump true)
      (jump b)) halt

abbrev machine : FinTM2 where
  K := Fin 2
  k₀ := 0
  k₁ := 1
  Γ _ := Symbol
  Λ := Bool
  σ := Option Symbol
  main := false
  initialState := none
  m := program

def state (b : Bool) (s : Word) (a : ℕ) : machine.Cfg := ⟨some b,none,![s,units a]⟩
abbrev Run (x y : machine.Cfg) (t : ℕ) := EvalsToInTime machine.step x (some y) t
def chain {x y z : machine.Cfg} {s t : ℕ} (a : Run x y s) (b : Run y z t) : Run x z (s+t) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ a b

macro "count_step" : tactic => `(tactic| (
  refine ⟨⟨1,?_⟩,le_rfl⟩
  apply congrArg some
  apply congrArg (TM2.Cfg.mk _ (none : Option Symbol))
  funext j
  fin_cases j <;> rfl))

def field (b : Bool) (k a : ℕ) (s : Word) :
    Run (state b (units k ++ token none :: s) a)
      (state (!b) s (if b then a+1 else a)) (k+1) := by
  induction k with
  | zero => cases b <;> count_step
  | succ k ih =>
    have step : Run (state b (units (k+1) ++ token none :: s) a)
        (state b (units k ++ token none :: s) a) 1 := by count_step
    simpa only [Nat.add_comm 1] using chain step ih

def scan {n : ℕ} (E : List (Arc n)) (a : ℕ) :
    Run (state false (rows E) a) (haltList machine (units (a+E.length))) ((rows E).length+1) := by
  induction E generalizing a with
  | nil => count_step
  | cons e es ih =>
    obtain ⟨u,v⟩ := e
    have run := chain (chain (field false u.val a (units v.val ++ token none :: rows es))
      (field true v.val a (rows es))) (ih (a+1))
    rw [List.length_cons,show a+(es.length+1) = a+1+es.length by omega]
    rw [show (rows ((u,v)::es)).length + 1 =
      u.val+1+(v.val+1)+((rows es).length+1) by simp [rows]; omega]
    exact run

def native {n : ℕ} (S : List (Fin n)) :
    let s := rows (diagonal S)
    TM2OutputsInTime machine s (some (units (fields s/2))) (s.length+1) := by
  dsimp only
  have init : initList machine (rows (diagonal S)) = state false (rows (diagonal S)) 0 := by
    apply congrArg (TM2.Cfg.mk _ (none : Option Symbol))
    funext j; fin_cases j <;> rfl
  rw [count]
  have run := scan (diagonal S) 0
  rw [← init,Nat.zero_add,show (diagonal S).length = S.length by simp [diagonal]] at run
  exact run
end
end OnlineReachabilityPreservers.AssignmentController.Counter
