import DirectedFlowCutGap.StateSequenceWire

/-! Serialize all machine fields and the entire unconsumed external port.
The latter is charged separately from the internal state size. -/
namespace DirectedFlowCutGap.MachineStateWire
open BinaryArithmetic (Bits)
open ImmutableReferenceSimulation
open SelfDelimitedWordProgram (encode encode_length)
open EncodedVertexInput (readWord readWord_prefix)
open StateFieldWire
open StateSequenceWire (put get decode linear)
variable {C : ℕ}

private theorem cells (l : Heap) (r : Bits) :
    get getCell (put putCell l r) = some (l,r) ∧
    (put putCell l r).length ≤ 3*PhysicalPrefixHeap.span l+1+r.length := by
  constructor
  · exact decode (fun c s => (cell c s).1)
      (fun c s => by cases c <;> simp [putCell] <;> omega) l r
  · exact linear (cost:=cellSize) (fun c s => (cell c s).2)
      (by intro c; cases c <;> simp [cellSize]) l r

private theorem frames (l : List (Frame Bits C)) (r : Bits) :
    get (getFrame C) (put putFrame l r) = some (l,r) ∧
    (put putFrame l r).length ≤ 3*(l.map MachineSnapshots.frame).sum+1+r.length := by
  constructor
  · apply decode (fun f s => (frame f s).1)
    intro f s
    unfold putFrame putPC
    rw [List.length_append,(reg _ _).2]
    simp [putRegs]
    omega
  · exact linear (cost:=MachineSnapshots.frame) (fun f s => (frame f s).2)
      (by intro f; unfold MachineSnapshots.frame; omega) l r

def write (s : BitState C) (r : Bits) :=
  put putCell s.heap (encode s.next ++ putRegs s.registers
    (put putFrame s.stack (putPC s.pc (encode s.source ++ r))))

def read (C : ℕ) (s : Bits) : Option (BitState C × Bits) := do
  let (heap,s) ← get getCell s
  let (next,s) ← readWord s
  let (registers,s) ← getRegs s
  let (stack,s) ← get (getFrame C) s
  let (label,s) ← getPC C s
  let (source,s) ← readWord s
  return (⟨heap,next,registers,stack,label,source⟩,s)

theorem exact (s : BitState C) (r : Bits) : read C (write s r) = some (s,r) := by
  simp [write,read,fun l t => (cells l t).1,fun l t => (frames (C:=C) l t).1,
    fun a t => (regs a t).1,fun i t => (pc (C:=C) i t).1,readWord_prefix]

theorem length (s : BitState C) (r : Bits) :
    (write s r).length ≤ 3*MachineSnapshots.size s + 2*s.source.length + r.length := by
  let a := encode s.source ++ r
  let b := putPC s.pc a
  let c := put putFrame s.stack b
  let d := putRegs s.registers c
  let e := encode s.next ++ d
  have width : a.length = 2*s.source.length+1+r.length := by simp only [a,List.length_append,encode_length]
  have label : b.length ≤ 2*C+1+a.length := (pc _ _).2
  have callers : c.length ≤ 3*(s.stack.map MachineSnapshots.frame).sum+1+b.length :=
    (frames _ _).2
  have current : d.length ≤ 2*MachineSnapshots.registers s.registers+c.length :=
    (regs _ _).2
  have cursor : e.length = 2*s.next.length+1+d.length := by
    unfold e
    rw [List.length_append,encode_length]
  have heap : (write s r).length ≤ 3*PhysicalPrefixHeap.span s.heap+1+e.length :=
    (cells _ e).2
  unfold MachineSnapshots.size
  omega

end DirectedFlowCutGap.MachineStateWire
