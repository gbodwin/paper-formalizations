import Spanning.RegularRead
import Spanning.ScanLaw

namespace Spanning.GeneralRead
open Memory.CPU PairSet
variable {n : ℕ} {G : Graph (Vertex n)} {m : Mode}

structure Layer (n : ℕ) where
  body : Regular.Tables n
  active : Vertex n → Bool
  twice : ℕ

noncomputable def pack (t : Table G m) (l : ℕ) : Layer n :=
  ⟨⟨t.c,table t.data.edges,table t.data.dict⟩,t.assigned,2*l⟩

def Valid (q : Layer n) :=
  Secure q.body.saved n ∧ Secure q.body.dict n ∧ q.twice ≤ 2*n

theorem pack_valid (t : Table G m) (l : ℕ) (b : l ≤ n) : Valid (pack t l) :=
  ⟨secure_table _,secure_table _,Nat.mul_le_mul_left 2 b⟩

theorem basic (t : Table G m) (l : ℕ) (u v : Vertex n) :
    (Regular.check m (pack t l).body u v).val =
      (decide (key u v ∈ t.data.edges) || t.test (key u v)) := by
  apply Bool.eq_iff_iff.mpr
  have no (b : Bool) : (!b) = true ↔ b = false := by cases b <;> decide
  simp only [Table.test,Bool.or_eq_true,decide_eq_true_eq,Bool.and_eq_true,no,Bool.or_eq_false_iff,decide_eq_false_iff_not]
  cases m <;> simp [Regular.check,seq_val,pack,key,load,Regular.left,Regular.combine,
    (Regular.test_key ..).1,member,Regular.absent,Mode.key,and_assoc]

/-- Reuse the regular test and separately retain all recorded edges.
The branch guard never suppresses a saved edge. -/
def atLayer (m : Mode) (q : Layer n) (u v : Vertex n) (d : ℕ) : Memory.CPU.Task Bool := do
  let x ← (⟨min u v,1⟩ : Memory.CPU.Task (Vertex n))
  let y ← (⟨max u v,1⟩ : Memory.CPU.Task (Vertex n))
  let a ← load q.active x
  let b ← load q.active y
  let s ← Regular.testKey q.body.saved (x,y)
  let z ← Regular.check m q.body u v
  (⟨s || (a && b && decide (d ≤ q.twice) && z),5⟩ : Memory.CPU.Task Bool)

theorem layer_cost (m : Mode) (q : Layer n) (u v : Vertex n) (d : ℕ) :
    (atLayer m q u v d).steps = 20*height n + 33 := by
  simp only [atLayer,seq_steps,load,(Regular.test_key ..).2,Regular.check_cost]
  omega

theorem layer_eq (t : Table G m) (l : ℕ) (degree : Vertex n → ℕ) (u v : Vertex n) :
    (atLayer m (pack t l) u v (min (degree u) (degree v))).val =
      t.accepts degree l (key u v) := by
  have d : min (degree u) (degree v) = min (degree (key u v).1) (degree (key u v).2) := by
    rcases le_total u v with h|h
    · rw [key,min_eq_left h,max_eq_right h]
    · rw [key,min_eq_right h,max_eq_left h]
      exact min_comm .. 
  have a : read (pack t l).body.saved (min u v,max u v) =
      decide (key u v ∈ t.data.edges) :=
    Bool.eq_iff_iff.mpr ((member _ _).trans (Iff.of_eq decide_eq_true_eq).symm)
  simp only [atLayer,seq_val,load,basic,(Regular.test_key ..).1,a,Table.accepts,d]
  cases decide (key u v ∈ t.data.edges) <;> simp [pack,key]

end Spanning.GeneralRead
