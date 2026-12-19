import DirectedFlowCutGap.MachineStateWire
import DirectedFlowCutGap.StateSourcePort

/-! A reversible stream of instruction-boundary states including all
remaining port bits. No implicit sharing between consecutive states. -/
namespace DirectedFlowCutGap.StateTraceWire
open BinaryArithmetic (Bits)
open ImmutableReferenceSimulation
open MachineSnapshots (capture size)
open MachineStateWire (write read)
open StateFieldWire
open StateSequenceWire (put get)
variable {C : ℕ}

private theorem grow {A : Type} {field : A → Bits → Bits}
    (h : ∀ a s, s.length ≤ (field a s).length) (l : List A) (r : Bits) :
    r.length ≤ (put field l r).length := by
  induction l with
  | nil => simp [put]
  | cons a xs ih =>
    rw [put,List.length_cons]
    exact (ih.trans (h a _)).trans (Nat.le_succ _)

private theorem reg_grow (a : Registers Bits) (s : Bits) : s.length ≤ (putRegs a s).length := by
  simp only [putRegs,List.length_append]
  omega

theorem grew (s : BitState C) (r : Bits) : r.length ≤ (write s r).length := by
  have fg (f : Frame Bits C) (t : Bits) : t.length ≤ (putFrame f t).length := by
    have h := reg_grow f.saved t
    unfold putFrame putPC
    rw [List.length_append,(reg _ _).2]
    omega
  unfold write
  apply le_trans _ (grow (field:=putCell) (fun c t => by cases c <;> simp [putCell] <;> omega) _ _)
  rw [List.length_append]
  apply le_trans _ (Nat.le_add_left _ _)
  apply le_trans _ (reg_grow _ _)
  apply le_trans _ (grow fg _ _)
  simp only [putPC,List.length_append]
  omega

def pack (l : List (BitState C)) (r : Bits) := put write l r

def unpack (C : ℕ) := get (read C)

theorem correct (l : List (BitState C)) (r : Bits) :
    unpack C (pack l r) = some (l,r) :=
  StateSequenceWire.decode MachineStateWire.exact grew l r

theorem length (l : List (BitState C)) (r : Bits) :
    (pack l r).length ≤ 3*(l.map size).sum + 2*(l.map StateSourcePort.width).sum +
      l.length+1+r.length := by
  unfold pack
  induction l with
  | nil => simp [put]
  | cons a xs ih =>
    have next := MachineStateWire.length a (put write xs r)
    simp only [List.map_cons,List.sum_cons,List.length_cons,put,StateSourcePort.width] at *
    omega

def allowance {R : Type*} [Semiring R] (c h b n src : R) :=
  3*MachineSnapshots.budget c h b n + 2*((n+1)*src)+(n+1)+1

theorem bounded {p : Program C} {s : BitState C} {h b : ℕ} (n : ℕ) (r : Bits)
    (ok : s.Bounded h b) :
    (pack (capture p n s) r).length ≤ allowance C h b n s.source.length + r.length := by
  obtain ⟨count,internal⟩ := MachineSnapshots.all_states (p:=p) n ok
  have port := StateSourcePort.total p n s
  apply (length _ _).trans
  unfold allowance
  omega

end DirectedFlowCutGap.StateTraceWire
