import Spanning.AdjacentRead
import Spanning.Rounds

namespace Spanning.CertRead
open Adjacency Memory Finset
variable {n : ℕ} {ds : List (RAM.Local n)} {ss : List (State (Vertex n))}

/-- One stored, queryable state per completed stage. -/
inductive Linked (n : ℕ) : List (RAM.Local n) → List (State (Vertex n)) → Prop
| nil : Linked n [] []
| cons {d : RAM.Local n} {s : State (Vertex n)} {ds ss} :
    RAM.Readable d → (∀ u v, RAM.answer d u v = strong s u v) →
    Linked n ds ss → Linked n (d::ds) (s::ss)

/-- Evaluate all k decoders. Four scalar operations cover list control
and joining the two bits. Each previous stage takes no input probes. -/
def ask (u v : Vertex n) : List (RAM.Local n) → CPU.Task Bool
| [] => ⟨false,1⟩
| d::tail =>
  let a := (readSSS n).promised d u v
  let b := ask u v tail
  ⟨a.val || b.val,a.steps + 4 + b.steps⟩

def reader (n : ℕ) := withMatrix (fun ds (u v : Vertex n) => ask u v ds)

theorem ask_cost (u v : Vertex n) (ds : List (RAM.Local n)) :
    (ask u v ds).steps = ds.length*(10*Nat.clog 2 n+13)+1 := by
  induction ds with
  | nil => simp [ask]
  | cons d ds ih =>
    simp only [ask,List.length_cons,readSSS,withMatrix,RAM.route_length,
      show RAM.setup.length = 7 from rfl,ih,height,Nat.succ_mul]
    omega

theorem Linked.count (h : Linked n ds ss) : ds.length = ss.length := by
  induction h <;> simp_all only [List.length_nil,List.length_cons]

theorem Linked.ask_eq (h : Linked n ds ss) (u v : Vertex n) :
    (ask u v ds).val = ss.any (fun s => s.query (key u v)) := by
  induction h with
  | nil => rfl
  | cons _ eq _ ih => simp only [ask,readSSS,withMatrix,eq,strong,ih,List.any_cons]

theorem Linked.answers (h : Linked n ds ss) (I : Input n) :
    Answers (reader n) ds I (Spanning.answers I.graph ss) := by
  constructor
  · intro u v
    simp [reader,withMatrix,h.ask_eq,Input.adj]
  · intro u v he
    simp [reader,withMatrix,h.ask_eq,he]

theorem read_limit (ds : List (RAM.Local n)) (u v : Vertex n) (a : Decoder n) :
    ((reader n).ordinary ds a u v).steps = ds.length*(10*Nat.clog 2 n+13)+3 := by
  simp only [reader,withMatrix,ask_cost]

end Spanning.CertRead
