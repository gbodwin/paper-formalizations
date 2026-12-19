import DirectedFlowCutGap.PhysicalPrefixWrite

/-! Each attempt receives the words read by two actual trie queries.
The second query starts in the heap returned by the first. -/
namespace DirectedFlowCutGap.PhysicalPrefixRead
open BinaryArithmetic (Bits)
open PrefixStateStore (snapshot)
open PhysicalPrefixWrite (write exact_write heap charge budget)
open AddressedCompactReadback (query query_spec queryBudget)

abbrev Transfer := (Bits × Bits) × ℕ

def transfer (fuel seen : Bits) : Transfer :=
  match write fuel seen with
  | none => (([],[]),4)
  | some s =>
    match query s.state [] with
    | none => (([],[]),s.operations+8)
    | some a =>
      match query a.state [true] with
      | none => (([],[]),s.operations+a.operations+12)
      | some b =>
        ((a.payload.getD [],b.payload.getD []),s.operations+a.operations+b.operations+16)

def readCharge {R : Type*} [Semiring R] (w k : R) :=
  let h := w+2*k+2
  let t := 7*k+4*w+6
  64*h^3+8*k+33+charge 19 h t+8*(w+t+1)+4*w+6

def bound {R : Type*} [Semiring R] (n : R) :=
  budget n+readCharge (heap n+3434) 0+readCharge (heap n+3434+1) 1+16

private theorem read_le {a b : ℕ} (k : ℕ) (le : a ≤ b) :
    queryBudget a k ≤ readCharge b k := by
  change readCharge a k ≤ _
  dsimp only [readCharge,charge]
  gcongr

set_option maxHeartbeats 800000 in
theorem exact_transfer (fuel seen : Bits) {n : ℕ} (width : fuel.length+seen.length ≤ n) :
    (transfer fuel seen).1 = (fuel,seen) ∧ (transfer fuel seen).2 ≤ bound n := by
  obtain ⟨s,typed,written,ready,same,space,paid⟩ := exact_write fuel seen width
  obtain ⟨a,extra,first,av,again,more,limited,_,_,_,costA⟩ :=
    query_spec s.state typed (snapshot fuel seen) [] ready same
  obtain ⟨b,_,second,bv,_,_,_,_,_,_,costB⟩ :=
    query_spec a.state typed (snapshot fuel seen) [true] again same
  have left : a.payload=some fuel := av
  have right : b.payload=some seen := bv
  have next : a.state.heap.length ≤ heap n+3434+1 := by
    rw [more,List.length_append]
    exact Nat.add_le_add space limited
  have ca : a.operations ≤ readCharge (heap n+3434) 0 := costA.trans (read_le 0 space)
  have cb : b.operations ≤ readCharge (heap n+3434+1) 1 := costB.trans (read_le 1 next)
  simp only [transfer,written,first,second,left,right,Option.getD_some,bound]
  exact ⟨trivial,Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add paid ca) cb) _⟩

theorem reload (fuel seen : Bits) : (transfer fuel seen).1 = (fuel,seen) :=
  (exact_transfer fuel seen le_rfl).1

end DirectedFlowCutGap.PhysicalPrefixRead
