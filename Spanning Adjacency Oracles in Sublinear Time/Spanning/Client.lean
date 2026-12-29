import Spanning.Adjacency

/-! Definition 1.1. A client can choose both the next pair and the
query interface using its entire earlier transcript. Legal edge promises
are checked only on the path taken by the mathematical oracle. -/
namespace Spanning.Adaptive
open Memory.CPU
variable {n : ℕ} {A : Type}

structure Request (n : ℕ) where
  promised : Bool
  u : Vertex n
  v : Vertex n

inductive Client (n : ℕ) (A : Type)
| stop (answer : A)
| ask (req : Request n) (next : Bool → Client n A)

abbrev Service (n : ℕ) := Request n → Memory.CPU.Task Bool

def listen (f : Service n) : Client n A → Memory.CPU.Task (List (Request n × Bool) × A)
| .stop a => ⟨([],a),0⟩
| .ask e next =>
  let q := f e
  let t := listen f (next q.val)
  ⟨((e,q.val)::t.val.1,t.val.2),q.steps+t.steps⟩

def ref (H : Graph (Vertex n)) : Service n :=
  fun e => ⟨decide (key e.u e.v ∈ H),0⟩

def lawful (I : Input n) (e : Request n) :=
  e.promised = true → key e.u e.v ∈ I.graph

def Valid (I : Input n) (H : Graph (Vertex n)) (c : Client n A) :=
  ∀ t ∈ (listen (ref H) c).val.1, lawful I t.1

def Works (I : Input n) (H : Graph (Vertex n)) (f : Service n) (b : ℕ) :=
  ∀ (A : Type) (c : Client n A), Valid I H c →
    (listen f c).val = (listen (ref H) c).val ∧
    (listen f c).steps ≤ (listen (ref H) c).val.1.length*b

theorem simulation {I : Input n} {H : Graph (Vertex n)} {f : Service n} {b : ℕ}
    (h : ∀ e, lawful I e → ((f e).val = true ↔ key e.u e.v ∈ H) ∧ (f e).steps ≤ b) :
    Works I H f b := by
  intro A c
  induction c with
  | stop a => simp [listen]
  | ask e next ih =>
    intro legal
    let bit := (ref H e).val
    obtain ⟨a,t⟩ := h e (legal (e,bit) (by rw [listen]; exact List.mem_cons_self))
    have eq : (f e).val = bit := Bool.eq_iff_iff.mpr (a.trans (by simp [bit,ref]))
    have tail : Valid I H (next bit) := by
      intro x hx
      apply legal x
      rw [listen]
      exact List.mem_cons_of_mem _ hx
    obtain ⟨u,v⟩ := ih bit tail
    rw [listen,listen]
    simp only [eq,u,List.length_cons,Nat.succ_mul]
    exact ⟨rfl,(Nat.add_le_add t v).trans_eq (Nat.add_comm ..)⟩

def pair (full edge : Vertex n → Vertex n → Memory.CPU.Task Bool) : Service n :=
  fun e => if e.promised then edge e.u e.v else full e.u e.v

theorem paired {I : Input n} {H : Graph (Vertex n)} {b : ℕ}
    {full edge : Vertex n → Vertex n → Memory.CPU.Task Bool}
    (h : ∀ u v, ((full u v).val = true ↔ key u v ∈ H) ∧
      (key u v ∈ I.graph → ((edge u v).val = true ↔ key u v ∈ H)) ∧
      (edge u v).steps ≤ b ∧ (full u v).steps ≤ b) :
    Works I H (pair full edge) b := by
  apply simulation
  intro e w
  obtain ⟨a,d,x,y⟩ := h e.u e.v
  unfold pair
  split
  · exact ⟨d (w (by assumption)),x⟩
  · exact ⟨a,y⟩

end Spanning.Adaptive
