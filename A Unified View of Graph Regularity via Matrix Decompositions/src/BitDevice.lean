import TagRun
import TransRun

namespace GraphRegularity.Occ.Stack
/-- The previous occupied masks and the new cut masks occupy two separate stacks.
Retain unused stack tails across phase changes, so nothing is bulk erased. -/
inductive Device where
  | load (old extra rev : Tape)
  | join (rev extra : Tape)
  | transpose (s : Tr.Config)
  | compare (g : Tape) (s : Tag.Config)
  | compact (g ref : Tape) (s : State)
deriving DecidableEq, Repr

def cycle : Device → Device
  | .load (b::p) e r => .load p e (b::r)
  | .load [] e r => .join r e
  | .join (b::r) e => .join r (b::e)
  | .join [] e => .transpose ⟨.next,e,[],[]⟩
  | .transpose s =>
    if s.pc = .stop then
      match s.saved with
      | [] => .compare s.input (Tag.beginOn s.out)
      | _::_ => .transpose s
    else .transpose (Tr.move s)
  | .compare g s =>
    if s.pc = .stop then
      match s.pending, s.tmp, s.out with
      | [], [], [] => .compact g s.reference (start s.saved)
      | _, _, _ => .compare g s
    else .compare g (Tag.move s)
  | .compact g r s => .compact g r (step s)

theorem loadRun (p e r : Tape) :
    cycle^[p.length] (.load p e r) = .load [] e (p.reverse ++ r) := by
  induction p generalizing r with
  | nil => simp
  | cons b p ih => rw [List.length_cons,Function.iterate_succ_apply,cycle,ih]; simp

theorem joinRun (r e : Tape) :
    cycle^[r.length] (.join r e) = .join [] (r.reverse ++ e) := by
  induction r generalizing e with
  | nil => simp
  | cons b r ih => rw [List.length_cons,Function.iterate_succ_apply,cycle,ih]; simp

theorem initRun (p e : Tape) :
    cycle^[2*p.length+2] (.load p e []) = .transpose ⟨.next,p ++ e,[],[]⟩ := by
  rw [show 2*p.length+2=1+(p.reverse.length+(1+p.length)) by rw [List.length_reverse]; omega,
    Function.iterate_add_apply,Function.iterate_add_apply,Function.iterate_add_apply,
    loadRun,Function.iterate_one,cycle,List.append_nil,joinRun,cycle,List.reverse_reverse]

theorem simulate {α : Type} (f : α → α) (inj : α → Device)
    (single : ∀ s, f s ≠ s → cycle (inj s) = inj (f s)) (t : ℕ) (s : α) :
    ∃ u ≤ t, cycle^[u] (inj s) = inj (f^[t] s) := by
  induction t generalizing s with
  | zero => exact ⟨0,le_rfl,rfl⟩
  | succ t ih =>
    by_cases h : f s = s
    · exact ⟨0,Nat.zero_le _,by rw [Function.iterate_fixed h]; rfl⟩
    obtain ⟨u,hu,e⟩ := ih (f s)
    exact ⟨u+1,Nat.succ_le_succ hu,by rw [Function.iterate_succ_apply,single s h,
      Function.iterate_succ_apply f,e]⟩

theorem simTr (t : ℕ) (s : Tr.Config) :
    ∃ u ≤ t, cycle^[u] (.transpose s) = .transpose (Tr.move^[t] s) := by
  apply simulate
  rintro ⟨pc,i,r,o⟩ g
  cases pc <;> first | rfl | exact False.elim (g rfl)

theorem simTag (g : Tape) (t : ℕ) (s : Tag.Config) :
    ∃ u ≤ t, cycle^[u] (.compare g s) = .compare g (Tag.move^[t] s) := by
  apply simulate
  rintro ⟨pc,p,c,r,t,o⟩ h
  cases pc <;> first | rfl | exact False.elim (h rfl)

theorem simStack (g r : Tape) (t : ℕ) (s : State) :
    cycle^[t] (.compact g r s) = .compact g r (step^[t] s) := by
  induction t generalizing s with
  | zero => rfl
  | succ t ih => rw [Function.iterate_succ_apply,cycle,ih,Function.iterate_succ_apply step]

end GraphRegularity.Occ.Stack
