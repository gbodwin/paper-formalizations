import Init
/-! A fixed nested-loop transducer on an explicit square table.
    Indices 0,1,... are the innermost loop variable, its parent, etc.
    Each primitive acts on a word. The only arithmetic increment is successor. -/
namespace Steal.Code
structure Table where
  n : Nat
  data : Fin n → Fin n → Nat
  small : ∀ x y, data x y ≤ 2
def Table.read (a : Table) (x y : Nat) :=
  if h : x < a.n then if g : y < a.n then a.data ⟨x,h⟩ ⟨y,g⟩ else 0 else 0

inductive Term
| const (n : Nat)
| dim
| idx (k : Nat)
| inc (x : Term)
| read (x y : Term)
| eq (x y : Term)
| conj (x y : Term)
| disj (x y : Term)
open Term
def bit (b : Bool) : Nat := if b then 1 else 0
@[simp] theorem bit_true (b : Bool) : (bit b == 1) = b := by cases b <;> rfl
def Term.val (a : Table) (r : List Nat) : Term → Nat
| const n => n
| dim => a.n
| idx k => r[k]?.getD 0
| inc x => x.val a r + 1
| read x y => a.read (x.val a r) (y.val a r)
| eq x y => bit (x.val a r == y.val a r)
| conj x y => bit ((x.val a r == 1) && (y.val a r == 1))
| disj x y => bit ((x.val a r == 1) || (y.val a r == 1))

inductive Prog
| empty
| emit (x : Term)
| seq (p q : Prog)
| branch (x : Term) (p q : Prog)
| loop (p : Prog)
open Prog
infixr:60 " ;; " => Prog.seq
def words : List Term → Prog
| [] => empty
| x :: xs => emit x ;; words xs

def Prog.run (a : Table) (r : List Nat) : Prog → List Nat
| empty => []
| emit x => [x.val a r]
| seq p q => p.run a r ++ q.run a r
| branch x p q => if x.val a r = 1 then p.run a r else q.run a r
| loop p => (List.finRange a.n).flatMap fun i => p.run a (i.val :: r)

inductive Poly
| c (k : Nat)
| var
| add (p q : Poly)
| mul (p q : Poly)
def Poly.atN (n : Nat) : Poly → Nat
| c k => k
| var => n
| add p q => p.atN n + q.atN n
| mul p q => p.atN n * q.atN n

def Term.cost : Term → Nat
| const _ | dim => 1
| idx k => k+1
| inc x => x.cost+1
| read x y | eq x y | conj x y | disj x y => x.cost+y.cost+1

def Prog.time (a : Table) (r : List Nat) : Prog → Nat
| empty => 1
| emit x => x.cost + 1
| seq p q => 1 + p.time a r + q.time a r
| branch x p q => x.cost + 1 + if x.val a r = 1 then p.time a r else q.time a r
| loop p => 1 + ((List.finRange a.n).map fun i => 1 + p.time a (i.val :: r)).sum

def Prog.bound : Prog → Poly
| empty => .c 1
| emit x => .c (x.cost+1)
| seq p q => .add (.add (.c 1) p.bound) q.bound
| branch x p q => .add (.c (x.cost+1)) (.add p.bound q.bound)
| loop p => .add (.c 1) (.mul .var (.add (.c 1) p.bound))

theorem sumBound {X : Type} (L : List X) (f : X → Nat) (k : Nat) (h : ∀ i, f i ≤ k) :
    (L.map f).sum ≤ L.length*k := by
  induction L with
  | nil => simp
  | cons x L ih =>
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact Nat.add_le_add ih (h x)

theorem polynomial (p : Prog) (a : Table) (r : List Nat) :
    p.time a r ≤ p.bound.atN a.n := by
  induction p generalizing r with
  | empty | emit => exact Nat.le_refl _
  | seq p q ih jh => exact Nat.add_le_add (Nat.add_le_add_left (ih r) 1) (jh r)
  | branch x p q ih jh =>
    simp only [Prog.time,Prog.bound,Poly.atN]
    have := ih r
    have := jh r
    split <;> omega
  | loop p ih =>
    simp only [Prog.time,Prog.bound,Poly.atN]
    apply Nat.add_le_add_left
    have h := sumBound (List.finRange a.n) (fun i => 1 + p.time a (i.val :: r))
      (1+p.bound.atN a.n) (fun _ => Nat.add_le_add_left (ih _) 1)
    rwa [List.length_finRange] at h

theorem output_bound (p : Prog) (a : Table) (r : List Nat) :
    (p.run a r).length ≤ p.time a r := by
  induction p generalizing r with
  | empty | emit => simp [Prog.run,Prog.time]
  | seq p q ih jh =>
    simp only [Prog.run,Prog.time,List.length_append]
    have := ih r
    have := jh r
    omega
  | branch x p q ih jh =>
    simp only [Prog.run,Prog.time]
    have := ih r
    have := jh r
    split <;> omega
  | loop p ih =>
    simp only [Prog.run,Prog.time,List.length_flatMap]
    generalize List.finRange a.n = L
    induction L with
    | nil => simp
    | cons i L h =>
      simp only [List.map_cons,List.sum_cons]
      have := ih (i.val :: r)
      omega
end Steal.Code
