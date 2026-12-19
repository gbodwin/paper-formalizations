import DirectedFlowCutGap.MachineSnapshots
import DirectedFlowCutGap.EncodedVertexInput

/-! A bit string for each immutable machine field. Word delimiters keep
high zeroes. Labels are checked against the actual program length. -/
namespace DirectedFlowCutGap.StateFieldWire
open BinaryArithmetic (Bits value value_bits)
open ImmutableReferenceSimulation
open SelfDelimitedWordProgram (encode encode_length)
open EncodedVertexInput (readWord readWord_prefix)

def putCell : Cell Bits → Bits → Bits
  | .nil,r => false :: r
  | .flag b,r => true :: false :: b :: r
  | .pair a b,r => true :: true :: (encode a ++ (encode b ++ r))

def getCell : Bits → Option (Cell Bits × Bits)
  | false :: r => some (.nil,r)
  | true :: false :: b :: r => some (.flag b,r)
  | true :: true :: r => do
    let (a,t) ← readWord r
    let (b,u) ← readWord t
    return (.pair a b,u)
  | _ => none

theorem cell (c : Cell Bits) (r : Bits) :
    getCell (putCell c r) = some (c,r) ∧ (putCell c r).length ≤ 2*cellSize c+r.length := by
  cases c <;> simp [getCell,putCell,readWord_prefix,cellSize,encode_length] <;> omega

def putRegs (a : Registers Bits) (r : Bits) :=
  encode a.a ++ (encode a.b ++ (encode a.c ++ (encode a.d ++ r)))

def getRegs (s : Bits) : Option (Registers Bits × Bits) := do
  let (a,s) ← readWord s
  let (b,s) ← readWord s
  let (c,s) ← readWord s
  let (d,s) ← readWord s
  return (⟨a,b,c,d⟩,s)

theorem regs (a : Registers Bits) (r : Bits) :
    getRegs (putRegs a r) = some (a,r) ∧
    (putRegs a r).length ≤ 2*MachineSnapshots.registers a+r.length := by
  simp [getRegs,putRegs,readWord_prefix,MachineSnapshots.registers,encode_length]
  omega

def putReg : Reg → Bits → Bits
  | .r0,r => false :: false :: r
  | .r1,r => false :: true :: r
  | .r2,r => true :: false :: r
  | .r3,r => true :: true :: r

def getReg : Bits → Option (Reg × Bits)
  | false :: false :: r => some (.r0,r)
  | false :: true :: r => some (.r1,r)
  | true :: false :: r => some (.r2,r)
  | true :: true :: r => some (.r3,r)
  | _ => none

theorem reg (a : Reg) (r : Bits) :
    getReg (putReg a r) = some (a,r) ∧ (putReg a r).length = r.length+2 := by
  cases a <;> exact ⟨rfl,rfl⟩

variable {C : ℕ}

def putPC (i : Fin C) (r : Bits) := encode i.val.bits ++ r

def getPC (C : ℕ) (s : Bits) : Option (Fin C × Bits) := do
  let (b,r) ← readWord s
  if h : value b < C then some (⟨value b,h⟩,r) else none

theorem pc (i : Fin C) (r : Bits) :
    getPC C (putPC i r) = some (i,r) ∧ (putPC i r).length ≤ 2*C+1+r.length := by
  have fit : i.val.size ≤ i.val := Nat.size_le.mpr Nat.lt_two_pow_self
  simp [putPC,getPC,readWord_prefix,value_bits,i.isLt,encode_length,Nat.size_eq_bits_len]
  omega

def putFrame (f : Frame Bits C) (r : Bits) :=
  putPC f.continuation (putReg f.destination (putRegs f.saved r))

def getFrame (C : ℕ) (s : Bits) : Option (Frame Bits C × Bits) := do
  let (i,s) ← getPC C s
  let (a,s) ← getReg s
  let (b,s) ← getRegs s
  return (⟨i,a,b⟩,s)

theorem frame (f : Frame Bits C) (r : Bits) :
    getFrame C (putFrame f r) = some (f,r) ∧
    (putFrame f r).length ≤ 2*MachineSnapshots.frame f+r.length := by
  obtain ⟨a,b⟩ := regs f.saved r
  obtain ⟨c,d⟩ := reg f.destination (putRegs f.saved r)
  obtain ⟨e,g⟩ := pc f.continuation (putReg f.destination (putRegs f.saved r))
  constructor
  · simp [getFrame,putFrame,e,c,a]
  · unfold putFrame MachineSnapshots.frame
    omega

end DirectedFlowCutGap.StateFieldWire
