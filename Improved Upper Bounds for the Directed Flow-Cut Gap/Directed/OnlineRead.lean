import Directed.HeightPlan
namespace Directed.Online
open Fair Fair.Code
variable {X Y : Type}
abbrev Tape := List Bool
abbrev Result (X : Type) := Option (X × Tape)

def pull : Tape → Code X → Result X
  | t, .emit x => some (x,t)
  | [], .fork _ _ _ => none
  | b::t, .fork q l r => pull t ((Code.fork q l r).step b)

theorem fork_step (q : ℚ) (l r : Code X) (g : X → Code Y) (b : Bool) :
    ((Code.fork q l r).bind g).step b = (((Code.fork q l r).step b).bind g) := by
  cases b <;> by_cases h : 2*q ≤ 1 <;>
    simp only [Code.bind,Code.step,h,Bool.false_eq_true,↓reduceIte]

theorem pull_bind (t : Tape) (c : Code X) (g : X → Code Y) :
    pull t (c.bind g) = (pull t c).bind (fun p => pull p.2 (g p.1)) := by
  induction t generalizing c with
  | nil => cases c <;> rfl
  | cons b t ih =>
    cases c with
    | emit => rfl
    | fork q l r =>
      change pull t (((Code.fork q l r).bind g).step b) = _
      rw [fork_step,ih,pull]

def out : Code X → Option X
  | .emit x => some x
  | .fork _ _ _ => none

def used (t : Tape) (z : Result X) := t.length - ((z.map Prod.snd).getD []).length

theorem pull_read (t : Tape) (c : Code X) :
    (pull t c).map Prod.fst = out (Code.read t c) ∧
    used t (pull t c) = spent t c ∧ (((pull t c).map Prod.snd).getD []).length ≤ t.length := by
  induction t generalizing c with
  | nil => cases c <;> exact ⟨rfl,rfl,le_rfl⟩
  | cons b t ih =>
    cases c with
    | emit x =>
      rw [stable,pull,spent]
      exact ⟨rfl,Nat.sub_self _,le_rfl⟩
    | fork q l r =>
      obtain ⟨a,d,k⟩ := ih ((Code.fork q l r).step b)
      rw [pull,Code.read,spent,List.length_cons]
      refine ⟨a,?_,by omega⟩
      unfold used at d ⊢
      rw [List.length_cons]
      omega

end Directed.Online
