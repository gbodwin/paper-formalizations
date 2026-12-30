import OnlineReachabilityPreservers.AssignmentNativeIndexQuota
import Mathlib.Data.Nat.Sqrt
/-! Unary square root. Starting with odd counter one, pay 1,3,5,… until
the remaining input is strictly smaller than the next odd counter. -/
namespace OnlineReachabilityPreservers.AssignmentRoot
open StateTransition Turing Turing.TM2.Stmt
noncomputable section

inductive L where
  | start | debit | refill | wipe
  deriving DecidableEq
instance : Fintype L where
  elems := {.start,.debit,.refill,.wipe}
  complete l := by cases l <;> decide

abbrev Code := StackMachineTag.Program (Fin 4) Unit L (Option Unit)
def pushOne (i : Fin 4) (next : Code) : Code := push i (fun _ => ()) next
def jump (l : L) : Code := load (fun _ => none) (goto fun _ => l)
def program : L → Code
  | .start => pushOne 2 (jump .debit)
  | .debit => pop 2 (fun _ x => x) <| branch Option.isSome
      (pop 0 (fun _ x => x) <| branch Option.isSome
        (pushOne 3 (jump .debit)) (jump .wipe))
      (pushOne 1 (pushOne 2 (pushOne 2 (jump .refill))))
  | .refill => pop 3 (fun _ x => x) <| branch Option.isSome
      (pushOne 2 (jump .refill)) (jump .debit)
  | .wipe => pop 2 (fun _ x => x) <| branch Option.isSome (jump .wipe)
      (pop 3 (fun _ x => x) <| branch Option.isSome (jump .wipe) halt)

abbrev machine : FinTM2 where
  K := Fin 4
  k₀ := 0
  k₁ := 1
  Γ _ := Unit
  Λ := L
  σ := Option Unit
  main := .start
  initialState := none
  m := program

def u (n : ℕ) := List.replicate n ()
def state (l : Option L) (n k a b : ℕ) : machine.Cfg := ⟨l,none,![u n,u k,u a,u b]⟩
abbrev Run (x y : machine.Cfg) (t : ℕ) := EvalsToInTime machine.step x (some y) t
def chain {x y z : machine.Cfg} {s t : ℕ} (a : Run x y s) (b : Run y z t) : Run x z (s+t) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans _ _ _ _ _ _ a b

macro "unit_step" : tactic => `(tactic| (
  refine ⟨⟨1,?_⟩,le_rfl⟩
  apply congrArg some
  apply congrArg (TM2.Cfg.mk _ (none : Option Unit))
  funext j
  fin_cases j <;> rfl))

def debit (n k a b m : ℕ) :
    Run (state (some .debit) (n+m) k (a+m) b) (state (some .debit) n k a (b+m)) m := by
  induction m generalizing b with
  | zero => exact ⟨⟨0,rfl⟩,le_rfl⟩
  | succ m ih =>
    have step : Run (state (some .debit) (n+m+1) k (a+m+1) b)
        (state (some .debit) (n+m) k (a+m) (b+1)) 1 := by unit_step
    simpa only [Nat.add_assoc,Nat.add_comm 1] using chain step (ih (b+1))

def refill (n k a m : ℕ) :
    Run (state (some .refill) n k a m) (state (some .debit) n k (a+m) 0) (m+1) := by
  induction m generalizing a with
  | zero => unit_step
  | succ m ih =>
    have step : Run (state (some .refill) n k a (m+1)) (state (some .refill) n k (a+1) m) 1 := by unit_step
    simpa only [Nat.add_assoc,Nat.add_comm 1] using chain step (ih (a+1))

def wipe (k a b : ℕ) : Run (state (some .wipe) 0 k a b) (state none 0 k 0 0) (a+b+1) := by
  induction a with
  | zero =>
    rw [zero_add]
    induction b with
    | zero => unit_step
    | succ b ih =>
      have step : Run (state (some .wipe) 0 k 0 (b+1)) (state (some .wipe) 0 k 0 b) 1 := by unit_step
      simpa only [Nat.add_comm 1] using chain step ih
  | succ a ih =>
    have step : Run (state (some .wipe) 0 k (a+1) b) (state (some .wipe) 0 k a b) 1 := by unit_step
    simpa only [Nat.add_assoc,Nat.add_comm 1] using chain step ih

def stages (n k m : ℕ) (sum : k+m = n.sqrt) :
    Run (state (some .debit) (n-k^2) k (2*k+1) 0) (state none 0 n.sqrt 0 0)
      (2*(n-k^2)+2*m+2*n+3) := by
  induction m generalizing k with
  | zero =>
    rw [Nat.add_zero] at sum
    subst k
    let r := n-n.sqrt^2
    let a := 2*n.sqrt-r
    have small : r ≤ 2*n.sqrt := by
      have := Nat.lt_succ_sqrt' n
      unfold r; rw [Nat.succ_eq_add_one,show (n.sqrt+1)^2 = n.sqrt^2+2*n.sqrt+1 by ring] at this; omega
    have eq : a+1+r = 2*n.sqrt+1 := by unfold a; omega
    have pay := debit 0 n.sqrt (a+1) 0 r
    rw [zero_add,eq] at pay
    have fail : Run (state (some .debit) 0 n.sqrt (a+1) r) (state (some .wipe) 0 n.sqrt a r) 1 := by unit_step
    have run := chain (chain pay fail) (wipe n.sqrt a r)
    refine ⟨run.toEvalsTo,run.steps_le_m.trans ?_⟩
    have := Nat.sqrt_le_self n
    omega
  | succ m ih =>
    have bound : (k+1)^2 ≤ n := (Nat.pow_le_pow_left (by omega : k+1 ≤ n.sqrt) 2).trans (Nat.sqrt_le' n)
    have eq : n-(k+1)^2+(2*k+1) = n-k^2 := by
      rw [show (k+1)^2 = k^2+(2*k+1) by ring] at bound ⊢
      omega
    let r := n-(k+1)^2
    have pay := debit (n-(k+1)^2) k 0 0 (2*k+1)
    rw [eq,zero_add] at pay
    have next : Run (state (some .debit) r k 0 (2*k+1)) (state (some .refill) r (k+1) 2 (2*k+1)) 1 := by unit_step
    have restore := refill r (k+1) 2 (2*k+1)
    rw [show 2+(2*k+1) = 2*(k+1)+1 by omega] at restore
    have run := chain (chain (chain pay next) restore) (ih (k+1) (by omega))
    exact ⟨run.toEvalsTo,run.steps_le_m.trans (by omega)⟩

noncomputable def nativeRun (n : ℕ) : TM2OutputsInTime machine (u n) (some (u n.sqrt)) (6*n+4) := by
  have init : Run (initList machine (u n)) (state (some .debit) n 0 1 0) 1 := by unit_step
  have run := chain init (stages n 0 n.sqrt (by omega))
  have stop : state none 0 n.sqrt 0 0 = haltList machine (u n.sqrt) := by
    apply congrArg (TM2.Cfg.mk (none : Option L) (none : Option Unit))
    funext j; fin_cases j <;> rfl
  rw [stop] at run
  have := Nat.sqrt_le_self n
  exact ⟨run.toEvalsTo,run.steps_le_m.trans (by simp only [zero_pow (by decide : (2:ℕ) ≠ 0),Nat.sub_zero]; omega)⟩

end
end OnlineReachabilityPreservers.AssignmentRoot
