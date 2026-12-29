import Spanning.PairSafe
import Spanning.RegularCor

namespace Spanning.Regular
open RAM PairSet Memory.CPU Color
variable {n : ℕ}

/-- A missing pair of heaps is the shortcut returning the input.
The mode is hardwired for one oracle. -/
structure Tables (n : ℕ) where
  label : Vertex n → Vertex n
  saved : Heap
  dict : Heap

abbrev Query (n : ℕ) := Option (Tables n)

def ready (q : Query n) : Prop :=
  ∀ d, q = some d → Secure d.saved n ∧ Secure d.dict n

def testKey (h : Heap) (e : Edge n) : Memory.CPU.Task Bool := do
  let a ← times n e.2.val
  let x ← add e.1.val a
  pureBit x
where
  pureBit (x : ℕ) : Memory.CPU.Task Bool :=
    ⟨(run h (route (height n)) {ptr := h.top,key := x}).value,(route (height n)).length⟩

def left (m : Mode) (x a : Vertex n) : Memory.CPU.Task (Vertex n) :=
  ⟨match m with | .three => x | .five => a,1⟩

def combine (s l r : Bool) (a b : Vertex n) : Memory.CPU.Task Bool :=
  ⟨s || (decide (a ≠ b) && !l && !r),6⟩

def check (m : Mode) (d : Tables n) (u v : Vertex n) : Memory.CPU.Task Bool := do
  let x ← (⟨min u v,1⟩ : Memory.CPU.Task (Vertex n))
  let y ← (⟨max u v,1⟩ : Memory.CPU.Task (Vertex n))
  let a ← load d.label x
  let b ← load d.label y
  let i ← left m x a
  let j ← left m y b
  let s ← testKey d.saved (x,y)
  let l ← testKey d.dict (i,b)
  let r ← testKey d.dict (j,a)
  combine s l r a b

def promised (m : Mode) (q : Query n) (u v : Vertex n) : Memory.CPU.Task Bool := do
  jump
  match q with
  | none => pure true
  | some d => check m d u v

def ordinary (m : Mode) (q : Query n) (I : Input n) (u v : Vertex n) : Memory.CPU.Task Bool := do
  let b ← promised m q u v
  pureBit b
where
  pureBit (b : Bool) : Memory.CPU.Task Bool := ⟨I.adj u v && b,2⟩

theorem test_key (h : Heap) (e : Edge n) :
    (testKey h e).val = read h e ∧ (testKey h e).steps = 5*height n+3 := by
  refine ⟨rfl,?_⟩
  change 1+(1+(route (height n)).length) = _
  rw [route_length]
  omega

theorem check_cost (m : Mode) (d : Tables n) (u v : Vertex n) :
    (check m d u v).steps = 15*height n + 21 := by
  simp only [check,seq_steps,load,left,(test_key ..).2,combine]
  omega

theorem time (m : Mode) (q : Query n) (I : Input n) (u v : Vertex n) :
    (promised m q u v).steps ≤ 15*height n + 22 ∧
    (ordinary m q I u v).steps = (promised m q u v).steps + 2 := by
  refine ⟨?_,rfl⟩
  cases q
  · change 1+0 ≤ _
    omega
  · simp only [promised,seq_steps,jump,check_cost]
    omega

noncomputable def pack (m : Mode) (G : Graph (Vertex n)) (D C : ℕ) (z : Choices n) : Tables n :=
  let c := centers G D C z.1
  let R := build G m c (stream z.2)
  ⟨c,table R.edges,table R.dict⟩

theorem prepared (m : Mode) (G : Graph (Vertex n)) (D C : ℕ) (z : Choices n) :
    ready (some (pack m G D C z)) := by
  intro d e
  cases e
  exact ⟨secure_table _,secure_table _⟩

end Spanning.Regular
