import ReachabilityPreservers.Separated

namespace ReachabilityPreservers.MDGC.Sparse
open Finset
variable {V : Type*}

structure Assignment (V : Type*) where
  gate : Rates
  level : Item V → Rates
  gain : V × V → ℚ

inductive Term (V : Type*) where
  | zero
  | cap (c : Sep.Atom)
  | aux (i : Item V) (a : Addr)
  | paid (p : V × V)

structure Row (V : Type*) where
  lhs : Term V
  rhs : List (Term V)

def eval (x : Assignment V) : Term V → ℚ
  | .zero => 0
  | .cap c => Sep.read x.gate c
  | .aux i a => x.level i a
  | .paid p => x.gain p

def holds (x : Assignment V) (r : Row V) := eval x r.lhs ≤ (r.rhs.map (eval x)).sum
def ok (x : Assignment V) (s : List (Row V)) := ∀ r ∈ s, holds x r
def check (x : Assignment V) (s : List (Row V)) :=
  s.all fun r => decide (eval x r.lhs ≤ (r.rhs.map (eval x)).sum)

theorem check_iff (x : Assignment V) (s : List (Row V)) : check x s = true ↔ ok x s := by
  simp [check,ok,holds]

theorem ok_cons (x : Assignment V) (r : Row V) (s : List (Row V)) :
    ok x (r::s) ↔ holds x r ∧ ok x s := List.forall_mem_cons

theorem ok_append (x : Assignment V) (s u : List (Row V)) :
    ok x (s++u) ↔ ok x s ∧ ok x u := List.forall_mem_append

def boxes (a : Addr) (c : Sep.Atom) : Tree V → List (Row V)
  | .nil | .leaf _ => []
  | .gate _ _ t => ⟨.zero,[.cap (some a)]⟩ :: ⟨.cap (some a),[.cap c]⟩ ::
    boxes (false::a) (some a) t
  | .fork l r => boxes (false::a) c l ++ boxes (true::a) c r

theorem box_ok (x : Assignment V) (a : Addr) (c : Sep.Atom) (t : Tree V) :
    ok x (boxes a c t) ↔ nested (Sep.read x.gate c) (fill x.gate a t) := by
  induction t generalizing a c with
  | nil | leaf => simp [ok,boxes,fill,nested]
  | gate E q t i =>
    rw [boxes,ok_cons,ok_cons,i,fill,nested]
    simp [holds,eval,Sep.read]
  | fork l r i j => rw [boxes,ok_append,i,j,fill,nested]

theorem box_size (a : Addr) (c : Sep.Atom) (t : Tree V) :
    (boxes a c t).length ≤ 2*size t ∧ ∀ r ∈ boxes a c t, r.rhs.length ≤ 2 := by
  induction t generalizing a c with
  | nil | leaf => simp [boxes]
  | gate E q t i =>
    obtain ⟨b,f⟩ := i (false::a) (some a)
    rw [boxes,size,List.length_cons,List.length_cons]
    exact ⟨by omega,by simp only [List.forall_mem_cons];exact ⟨by simp,by simp,f⟩⟩
  | fork l r i j =>
    obtain ⟨u,f⟩ := i (false::a) c
    obtain ⟨v,g⟩ := j (true::a) c
    rw [boxes,size,List.length_append,List.forall_mem_append]
    exact ⟨by omega,f,g⟩

variable [LinearOrder V]

/-- One level per node and incidence. Gates forward to their child.
Forks impose the cap inequality and the two-child inequality separately. -/
def block (i : Item V) (a : Addr) (c : Sep.Atom) : Tree V → List (Row V)
  | .nil => [⟨.aux i a,[]⟩]
  | .leaf g => [⟨.aux i a,[if key i = g then .cap c else .zero]⟩]
  | .gate _ _ t => ⟨.aux i a,[.aux i (false::a)]⟩ :: block i (false::a) (some a) t
  | .fork l r => ⟨.aux i a,[.cap c]⟩ ::
    ⟨.aux i a,[.aux i (false::a),.aux i (true::a)]⟩ ::
    (block i (false::a) c l ++ block i (true::a) c r)

theorem block_size (i : Item V) (a : Addr) (c : Sep.Atom) (t : Tree V) :
    (block i a c t).length ≤ 2*size t ∧ ∀ r ∈ block i a c t, r.rhs.length ≤ 2 := by
  induction t generalizing a c with
  | nil | leaf => simp [block,size]
  | gate E q t h =>
    obtain ⟨b,f⟩ := h (false::a) (some a)
    rw [block,size,List.length_cons,List.forall_mem_cons]
    exact ⟨by omega,by simp,f⟩
  | fork l r h j =>
    obtain ⟨u,f⟩ := h (false::a) c
    obtain ⟨v,g⟩ := j (true::a) c
    rw [block,size,List.length_cons,List.length_cons,List.length_append,List.forall_mem_cons,
      List.forall_mem_cons,List.forall_mem_append]
    exact ⟨by omega,by simp,by simp,f,g⟩
end ReachabilityPreservers.MDGC.Sparse
