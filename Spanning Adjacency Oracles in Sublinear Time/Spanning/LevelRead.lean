import Spanning.RegularQuery
import Spanning.LevelQuery

namespace Spanning.Levels
open PairSet Memory.CPU
variable {n : ℕ} {I : Input n}

structure Index (n : ℕ) where
  limit : Vertex n → ℕ
  row : ℕ → Vertex n → Option (Vertex n)
  edges : RAM.Heap
  witnesses : RAM.Heap

def pairs (p : Schedule I) : Graph (Vertex n) :=
  Finset.univ.filter fun e => (witness p e.1 e.2).isSome

noncomputable def index (p : Schedule I) : Index n :=
  ⟨stop p,start p,table (saved p),table (pairs p)⟩

theorem index_ready (p : Schedule I) :
    Secure (index p).edges n ∧ Secure (index p).witnesses n :=
  ⟨secure_table _,secure_table _⟩

theorem indexed (p : Schedule I) (v c : Vertex n) :
    read (index p).witnesses (v,c) = (witness p v c).isSome := by
  apply Bool.eq_iff_iff.mpr
  rw [index]
  simp [member,pairs]

/-- A row entry uses the row offset, the vertex offset and a load.
Store the optional label in one word, with n as the absent value. -/
def get (q : Index n) (t : ℕ) (v : Vertex n) : Memory.CPU.Task (Option (Vertex n)) :=
  ⟨q.row t v,3⟩

def testSide (q : Index n) (t : ℕ) (v w : Vertex n) : Memory.CPU.Task Bool := do
  let a ← get q t v
  let b ← get q t w
  let c ← (⟨b.getD w,2⟩ : Memory.CPU.Task (Vertex n))
  let r ← Regular.testKey q.witnesses (v,c)
  (⟨!(decide (a = some c) || r),3⟩ : Memory.CPU.Task Bool)

theorem side_cost (q : Index n) (t : ℕ) (v w : Vertex n) :
    (testSide q t v w).steps = 5*height n+14 := by
  simp only [testSide,seq_steps,get,(Regular.test_key ..).2]
  omega

theorem test_side (p : Schedule I) (v w : Vertex n) :
    (testSide (index p) (stop p v) v w).val = side p v w := by
  simp only [testSide,seq_val,(Regular.test_key ..).1,indexed]
  rfl

def runQuery (q : Index n) (u v : Vertex n) : Memory.CPU.Task Bool := do
  let x ← (⟨min u v,1⟩ : Memory.CPU.Task (Vertex n))
  let y ← (⟨max u v,1⟩ : Memory.CPU.Task (Vertex n))
  let a ← load q.limit x
  let b ← load q.limit y
  let s ← Regular.testKey q.edges (x,y)
  let h ← lt b a
  let d ← test h
  let r ← (if d then testSide q b y x else testSide q a x y)
  (⟨s || r,1⟩ : Memory.CPU.Task Bool)

theorem query_cost (q : Index n) (u v : Vertex n) :
    (runQuery q u v).steps = 10*height n+24 := by
  simp only [runQuery,seq_steps,(Regular.test_key ..).2,load,lt,test]
  split <;> rw [side_cost] <;> omega

theorem query_eq (p : Schedule I) (u v : Vertex n) :
    (runQuery (index p) u v).val = answers p u v := by
  have h : read (index p).edges (key u v) = decide (key u v ∈ saved p) :=
    Bool.eq_iff_iff.mpr ((member _ _).trans (Iff.of_eq decide_eq_true_eq).symm)
  simp only [runQuery,seq_val,(Regular.test_key ..).1,load,lt,test,decide_eq_true_eq]
  change (read (index p).edges (key u v) ||
    (if stop p (max u v) < stop p (min u v) then
      testSide (index p) (stop p (max u v)) (max u v) (min u v) else
      testSide (index p) (stop p (min u v)) (min u v) (max u v)).val) = _
  rw [h,answers,lookup]
  by_cases e : stop p (max u v) < stop p (min u v)
  · simp [key,e,not_le.mpr e,test_side]
  · simp [key,e,le_of_not_gt e,test_side]

end Spanning.Levels
