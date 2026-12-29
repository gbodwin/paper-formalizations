import Spanning.Stages

/-! Input interface and promised versus ordinary adjacency bits. The
unit-cost trace measures *abstract* lookups only, not a RAM implementation. -/
namespace Spanning
variable {n : ℕ}
abbrev Vertex (n : ℕ) := Fin n

def key (u v : Vertex n) := (min u v, max u v)

theorem key_swap (u v : Vertex n) : key u v = key v u := by
  simp [key,min_comm u v,max_comm u v]

theorem canonical {G : Graph (Vertex n)} (h : Simple G) {e : Vertex n × Vertex n}
    (he : e ∈ G) : key e.1 e.2 = e := by
  simp [key,min_eq_left (h e he).le,max_eq_right (h e he).le]

structure Input (n : ℕ) where
  graph : Graph (Vertex n)
  simple : Simple graph
  neighbors : Vertex n → List (Vertex n)
  unique : ∀ u, (neighbors u).Nodup
  exactList : ∀ u v, v ∈ neighbors u ↔ key u v ∈ graph

def Input.degree (i : Input n) (u : Vertex n) := (i.neighbors u).length
def Input.entry (i : Input n) (u : Vertex n) (j : ℕ) := (i.neighbors u)[j]?
def Input.adj (i : Input n) (u v : Vertex n) := decide (key u v ∈ i.graph)

inductive Probe (n : ℕ)
| degree (u : Vertex n)
| entry (u : Vertex n) (j : ℕ)
| matrix (u v : Vertex n)

/-- Explicit adaptive probe trees with a depth cap. Fixing a tape fixes a tree.
Codes are degree, optional vertex (n for absent), and a bit, respectively. -/
def Input.reply (i : Input n) : Probe n → ℕ
| .degree u => i.degree u
| .entry u j => ((i.entry u j).map Fin.val).getD n
| .matrix u v => (i.adj u v).toNat

inductive Tree (n : ℕ) (A : Type) : ℕ → Type
| done {t : ℕ} (a : A) : Tree n A t
| call {t : ℕ} (p : Probe n) (next : ℕ → Tree n A t) : Tree n A (t+1)

variable {A : Type} {t : ℕ}
def Tree.run (i : Input n) : {t : ℕ} → Tree n A t → A × ℕ
| _, .done a => (a,0)
| _, .call p f =>
  let z := run i (f (i.reply p))
  (z.1,z.2+1)

theorem Tree.cost (i : Input n) (T : Tree n A t) : (T.run i).2 ≤ t := by
  induction T with
  | done => exact Nat.zero_le _
  | call p _ ih => exact Nat.succ_le_succ (ih (i.reply p))

abbrev Decoder (n : ℕ) := Vertex n → Vertex n → Bool

def strong (s : State (Vertex n)) : Decoder n := fun x y => s.query (key x y)
def weak (s : State (Vertex n)) (i : Input n) : Decoder n :=
  fun x y => i.adj x y && strong s x y

theorem strong_spec (s : State (Vertex n)) (i : Input n) (x y : Vertex n)
    (q : key x y ∈ i.graph) :
    strong s x y = true ↔ key x y ∈ State.output i.graph s := by
  simp [strong,State.output,q]

theorem weak_spec (s : State (Vertex n)) (i : Input n) (x y : Vertex n) :
    weak s i x y = true ↔ key x y ∈ State.output i.graph s := by
  simp [weak,Input.adj,strong,State.output]

end Spanning
