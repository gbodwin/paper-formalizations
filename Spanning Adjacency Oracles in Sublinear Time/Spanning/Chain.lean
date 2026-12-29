import Spanning.Engine

/-! Historical component lists use a monotone heap. Address zero is the
empty list. Every cons allocates one pair of words. -/
namespace Spanning.Memory
open Sampling
variable {V : Type}

structure Chain (V : Type) where
  last : ℕ
  vertex : ℕ → V
  tail : ℕ → ℕ

def Path (a : Chain V) (p : ℕ) : List V → Prop
| [] => p = 0
| x::xs => 0 < p ∧ p ≤ a.last ∧ a.vertex p = x ∧ Path a (a.tail p) xs

def Extends (a b : Chain V) :=
  a.last ≤ b.last ∧ ∀ i ≤ a.last, b.vertex i = a.vertex i ∧ b.tail i = a.tail i

def push (a : Chain V) (x : V) (p : ℕ) : Chain V :=
  ⟨a.last+1,Function.update a.vertex (a.last+1) x,Function.update a.tail (a.last+1) p⟩

variable {a b c : Chain V} {p : ℕ} {xs : List V}

theorem Extends.trans (one : Extends a b) (two : Extends b c) : Extends a c := by
  refine ⟨one.1.trans two.1,?_⟩
  intro i h
  obtain ⟨v,t⟩ := one.2 i h
  obtain ⟨u,r⟩ := two.2 i (h.trans one.1)
  exact ⟨u.trans v,r.trans t⟩

theorem Path.mono (h : Path a p xs) (e : Extends a b) : Path b p xs := by
  induction xs generalizing p with
  | nil => exact h
  | cons x xs ih =>
    obtain ⟨l,m,u,r⟩ := h
    obtain ⟨v,t⟩ := e.2 p m
    rw [Path,t]
    exact ⟨l,m.trans e.1,v.trans u,ih r⟩

theorem push_extends (a : Chain V) (x : V) (p : ℕ) : Extends a (push a x p) := by
  refine ⟨Nat.le_succ _,?_⟩
  intro i hi
  have ne : i ≠ a.last+1 := by omega
  exact ⟨Function.update_of_ne ne ..,Function.update_of_ne ne ..⟩

theorem Path.cons (h : Path a p xs) (x : V) : Path (push a x p) (a.last+1) (x::xs) := by
  rw [Path]
  have t : (push a x p).tail (a.last+1) = p := Function.update_self ..
  rw [t]
  exact ⟨Nat.succ_pos _,le_rfl,Function.update_self ..,h.mono (push_extends ..)⟩

structure Table (V : Type) where
  mem : Chain V
  head : V → ℕ
  count : V → ℕ

def Represents (m : Table V) (r : V → Row V) :=
  ∀ v, Path m.mem (m.head v) (r v).members ∧ m.count v = (r v).members.length ∧
    (r v).count = m.count v

def init (n : ℕ) (base : Vertex n) : Table (Vertex n) :=
  ⟨⟨n,fun i => if h : i-1 < n then ⟨i-1,h⟩ else base,fun _ => 0⟩,
    fun v => v.val+1, fun _ => 1⟩

theorem init_ok {n : ℕ} (base : Vertex n) :
    Represents (init n base) single := by
  intro v
  refine ⟨⟨Nat.succ_pos _,v.isLt,?_,rfl⟩,rfl,rfl⟩
  simp [init,v.isLt]

end Spanning.Memory
