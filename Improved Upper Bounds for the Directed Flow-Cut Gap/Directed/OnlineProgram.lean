import Directed.OnlineLoop
namespace Directed.Online
open Maker Fair Height
variable {X : Type} {u : Runner X} {c : Code X} {m : ℕ}

def repeatRuns (u : Runner X) : ℕ → Runner (List X)
  | 0 => done []
  | k+1 => chain u fun x => chain (repeatRuns u k) fun xs => done (x::xs)

theorem repeat_spec (e : Models u c m) (k : ℕ) :
    Models (repeatRuns u k) (Maker.copies c k) (k*m) := by
  induction k with
  | zero => exact atom _ _
  | succ k ih =>
    rw [repeatRuns,Maker.copies,Nat.succ_mul,Nat.add_comm]
    apply e.thenDo
    intro x
    simpa only [Nat.add_zero] using! ih.thenDo (g:=fun xs => done (x::xs))
      (f:=fun xs => .emit (x::xs)) (fun _ => atom _ 0)

variable {V : Type} [Fintype V] [LinearOrder V] (G : V → V → Prop) [DecidableRel G]
    {rate : Tariff V} {L : ℚ}

def policy (rate : Tariff V) (L : ℚ) (C : ℕ) : Runner (Finset V) :=
  let n := Fintype.card V
  let s := once G (logarithmic n) rate L
  chain (repeatRuns s (rounds n*C)) fun xs => done (answer xs)

def run (L : ℚ) (C : ℕ) := policy G (fun _ _ _ _ => 1) L C
def steps (n C : ℕ) := rounds n*C*n^2

theorem policy_spec (h : Limited rate L m) (C : ℕ) :
    let n := Fintype.card V
    Models (policy G rate L C) (algorithm G L C) (steps n C*m) := by
  intro n
  have e := repeat_spec (once_spec G (logarithmic n) h) (rounds n*C)
  unfold steps
  rw [Nat.mul_assoc (rounds n*C)]
  simpa only [Nat.add_zero] using! e.thenDo (g:=fun xs => done (answer xs))
    (f:=fun xs => .emit (answer xs)) (fun _ => atom _ 0)

theorem run_spec (L : ℚ) (C : ℕ) :
    Models (run G L C) (algorithm G L C) (steps (Fintype.card V) C) := by
  have h : Limited (V:=V) (fun _ _ _ _ => 1) L 1 := fun _ _ _ => le_rfl
  simpa only [Nat.mul_one] using! policy_spec G h C

theorem accounting (L : ℚ) (C : ℕ) (t : Tape) :
    let n := Fintype.card V
    let v := policy G (charge G) L C t
    v.2 = (run G L C t).2 ∧ v.1 ≤ steps n C*perStep n L := by
  have h : Limited (charge G) L (perStep (Fintype.card V) L) := fun r => charge_bound G r
  have e := policy_spec G h C
  exact ⟨(e.same t).trans ((run_spec G L C).same t).symm,e.bound t⟩

theorem finite (L : ℚ) (C : ℕ) (t : Tape) :
    let r := run G L C t
    let c := algorithm G L C
    r.1 ≤ steps (Fintype.card V) C ∧
    r.2.map Prod.fst = out (metered t c).2 ∧ used t r.2 = Code.spent t c := by
  intro r c
  have e := run_spec G L C
  have p := pull_read t c
  refine ⟨e.bound t,?_,?_⟩
  · rw [(meter t c).1]
    exact (congrArg (Option.map Prod.fst) (e.same t)).trans p.1
  exact (congrArg (used t) (e.same t)).trans p.2.1
end Directed.Online
