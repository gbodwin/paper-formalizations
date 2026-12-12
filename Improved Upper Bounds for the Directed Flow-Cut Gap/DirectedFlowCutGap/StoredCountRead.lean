import DirectedFlowCutGap.StoredCountTrace

/-! Read both binary results from one physical machine. Readback of the
second word starts in the store resulting from the first read. -/
namespace DirectedFlowCutGap.StoredCountRead

open ImmutableReferenceSimulation BinaryArithmetic
open AddressedCachedController (Machine Represents ExtentWithin)
open AddressedCachedTableRead (word word_metered queryCells queryWork)
open StoredCountTrace (Answer)

structure Counts where
  bound : Bits
  fuel : Bits
  source : Bits
  deriving Repr, BEq

def read (cap : ℕ) (m : Machine 48) : Option Counts × ℕ :=
  match word m.base (cap+1) m.physical m.registers.b with
  | none => (none,8)
  | some first =>
    match word m.base (cap+1) first.state m.registers.d with
    | none => (none,first.operations+8)
    | some last =>
      (some ⟨first.data,last.data,last.state.source⟩,first.operations+last.operations+16)

def limit (cap P E B : ℕ) : ℕ :=
  4*(cap+1)*queryWork (P+4*(cap+1)*queryCells E B) E B+16

set_option maxHeartbeats 550000 in
theorem read_spec {H B E P cap n : ℕ} {m : Machine 48} {s out : BitState 48}
    (rep : Represents m out) (bounded : out.Bounded H B) (extent : ExtentWithin m E)
    (size : m.physical.records ≤ P) (answer : Answer s out n) (len : n ≤ cap) :
    (read cap m).1 = some ⟨n.bits,n.size.bits,s.source⟩ ∧ (read cap m).2 ≤ limit cap P E B := by
  have ptr : value m.registers.b = (eraseState out).registers.b := by rw [rep.registers]; rfl
  have width : m.registers.b.length ≤ B := by rw [rep.registers]; exact bounded.2.2.2.1.2.1
  have ptr' : value m.registers.d = (eraseState out).registers.d := by rw [rep.registers]; rfl
  have width' : m.registers.d.length ≤ B := by rw [rep.registers]; exact bounded.2.2.2.1.2.2.2
  have bound : BooleanTableRead.BoolList (eraseHeap out.heap) (eraseState out).registers.b n.bits := answer.bound
  have fuel : BooleanTableRead.BoolList (eraseHeap out.heap) (eraseState out).registers.d n.size.bits := answer.fuel
  have k : n.size ≤ cap := (Nat.size_le.mpr Nat.lt_two_pow_self).trans len
  have f : n.size.size ≤ cap := (Nat.size_le.mpr Nat.lt_two_pow_self).trans k
  let Q := queryCells E B
  have both : 4*(cap+1)*Q = 2*(cap+1)*Q+2*(cap+1)*Q := by ring
  have start : m.physical.records+2*(cap+1)*Q ≤ P+4*(cap+1)*Q := by omega
  obtain ⟨first,ran,eq,kept,saved,space,paid⟩ := word_metered bound m.base (cap+1)
    (by rw [Nat.size_eq_bits_len]; exact Nat.lt_succ_of_le k)
    m.physical m.registers.b ptr rep.store bounded.2.2.1 extent.base width start
  have next : first.state.records+2*(cap+1)*Q ≤ P+4*(cap+1)*Q := by
    change first.state.records ≤ m.physical.records+2*(cap+1)*Q at space
    omega
  obtain ⟨last,ran',eq',kept',_,_,paid'⟩ := word_metered fuel m.base (cap+1)
    (by rw [Nat.size_eq_bits_len]; exact Nat.lt_succ_of_le f)
    first.state m.registers.d ptr' saved bounded.2.2.1 extent.base width' next
  simp only [read,ran,ran',eq,eq',kept'.tape,kept.tape,rep.tape,answer.tape]
  refine ⟨trivial,Nat.add_le_add_right ((Nat.add_le_add paid paid').trans ?_) 16⟩
  unfold Q
  exact le_of_eq (by ring)

end DirectedFlowCutGap.StoredCountRead
