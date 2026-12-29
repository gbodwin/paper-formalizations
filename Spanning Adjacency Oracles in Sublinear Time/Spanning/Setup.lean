import Spanning.Addressable
import Spanning.Micro

namespace Spanning.RAM
open Random
variable {n : ℕ}

/-- The input pair and n are read-only. Every vertex register has type
Fin n. The arithmetic register also holds the full edge address. -/
structure InRegs (n : ℕ) where
  lo : Vertex n
  hi : Vertex n
  idx : ℕ
  leftName : Vertex n
  rightName : Vertex n
  distinct : Bool

inductive Init
| lower | upper | product | add | nameL | nameR | compare

def prepare (d : Local n) (u v : Vertex n) (s : InRegs n) : Init → InRegs n
| .lower => {s with lo := min u v}
| .upper => {s with hi := max u v}
| .product => {s with idx := n*s.hi.val}
| .add => {s with idx := s.lo.val+s.idx}
| .nameL => {s with leftName := d.names s.lo}
| .nameR => {s with rightName := d.names s.hi}
| .compare => {s with distinct := decide (s.leftName ≠ s.rightName)}

def setup : List Init := [.lower,.upper,.product,.add,.nameL,.nameR,.compare]

def initial (u v : Vertex n) : InRegs n := ⟨u,v,0,u,v,false⟩

def inputRegs (d : Local n) (u v : Vertex n) :=
  setup.foldl (prepare d u v) (initial u v)

def initSafe (d : Local n) (u v : Vertex n) (B : ℕ) : List Init → InRegs n → Prop
| [], s => s.idx ≤ B
| i::p, s => s.idx ≤ B ∧ initSafe d u v B p (prepare d u v s i)

theorem setup_safe (d : Local n) (u v : Vertex n) (B : ℕ) (le : 2^height n ≤ B) :
    initSafe d u v B setup (initial u v) := by
  have h := (fits (key u v)).le.trans le
  have l : n*(key u v).2.val ≤ B := (Nat.le_add_left ..).trans h
  exact ⟨Nat.zero_le _,Nat.zero_le _,Nat.zero_le _,l,h,h,h,h⟩

def startRegs (d : Local n) (u v : Vertex n) : Regs :=
  {ptr := d.mem.top, key := (inputRegs d u v).idx}

def answer (d : Local n) (u v : Vertex n) :=
  (run d.mem (route (height n)) (startRegs d u v)).value || (inputRegs d u v).distinct

def ordinaryAnswer (d : Local n) (I : Input n) (u v : Vertex n) :=
  I.adj u v && answer d u v

theorem answer_eq (d : Local n) (u v : Vertex n) :
    answer d u v = (d.promised u v).1 := by
  rw [answer,route_value]
  rfl

theorem ordinaryAnswer_eq (d : Local n) (I : Input n) (u v : Vertex n) :
    ordinaryAnswer d I u v = (d.ordinary I u v).1 := by
  rw [ordinaryAnswer,answer_eq]
  rfl

end Spanning.RAM
