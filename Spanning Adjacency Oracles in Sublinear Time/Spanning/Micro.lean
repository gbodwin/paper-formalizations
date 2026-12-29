import Spanning.Heap

/-! A straight-line decoder. Node fields occupy separate memory banks
indexed by the same node address. Instructions have no graph argument. -/
namespace Spanning.RAM

structure Regs where
  ptr : ℕ
  key : ℕ
  side : ℕ := 0
  left : ℕ := 0
  right : ℕ := 0
  value : Bool := false

inductive Op
| parity | readLeft | readRight | mux | shift | leaf

def step (H : Heap) (s : Regs) : Op → Regs
| .parity => {s with side := s.key % 2}
| .readLeft => {s with left := (H.cells s.ptr).left}
| .readRight => {s with right := (H.cells s.ptr).right}
| .mux => {s with ptr := if s.side = 0 then s.left else s.right}
| .shift => {s with key := s.key / 2}
| .leaf => {s with value := (H.cells s.ptr).bit}

def run (H : Heap) : List Op → Regs → Regs
| [], s => s
| i::p, s => run H p (step H s i)

def route : ℕ → List Op
| 0 => [.leaf]
| h+1 => .parity :: .readLeft :: .readRight :: .mux :: .shift :: route h

theorem route_length (h : ℕ) : (route h).length = 5*h+1 := by
  induction h with
  | zero => rfl
  | succ h ih => simp only [route,List.length_cons,ih]; omega

theorem route_value (H : Heap) (s : Regs) (h : ℕ) :
    (run H (route h) s).value = (lookup H s.ptr s.key h).1 := by
  induction h generalizing s with
  | zero => rfl
  | succ h ih =>
    rw [route,run,run,run,run,run,ih]
    rfl

def Fits (H : Heap) (B : ℕ) (s : Regs) :=
  H.top ≤ B ∧ s.ptr ≤ H.top ∧ s.key ≤ B ∧ s.side ≤ 1 ∧ s.left ≤ H.top ∧ s.right ≤ H.top

def Safe (H : Heap) (B : ℕ) : List Op → Regs → Prop
| [], s => Fits H B s
| i::p, s => Fits H B s ∧ Safe H B p (step H s i)

variable {H : Heap} {B h p : ℕ} {t : Bits} {s : Regs}

theorem denotes.addr (a : denotes H p t h) : p ≤ H.top := by
  cases h <;> rw [denotes] at a <;> exact a.1

theorem route_safe (a : denotes H s.ptr t h) (f : Fits H B s) : Safe H B (route h) s := by
  induction h generalizing s t with
  | zero => exact ⟨f,f⟩
  | succ h ih =>
    rw [denotes] at a
    have l := a.2.1.addr
    have r := a.2.2.addr
    have small : s.key % 2 ≤ 1 := by omega
    obtain ⟨cap,v,k,par,bl,br⟩ := f
    have child : denotes H (if s.key%2=0 then (H.cells s.ptr).left else (H.cells s.ptr).right)
        (if s.key%2=0 then t.left else t.right) h := by
      split
      · exact a.2.1
      · exact a.2.2
    have z := child.addr
    rw [route]
    refine ⟨⟨cap,v,k,par,bl,br⟩,⟨cap,v,k,small,bl,br⟩,
      ⟨cap,v,k,small,l,br⟩,⟨cap,v,k,small,l,r⟩,⟨cap,z,k,small,l,r⟩,?_⟩
    exact ih child ⟨cap,z,(Nat.div_le_self s.key 2).trans k,small,l,r⟩

end Spanning.RAM
