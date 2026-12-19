import DirectedFlowCutGap.PhysicalPrefixRead

/-! Bound the entire final heap of one transfer, including cells that are
no longer reachable. Binary references retain their high zero bits.
The footprint and traversal refer to immutable cells. -/
namespace DirectedFlowCutGap.PhysicalPrefixHeap
open BinaryArithmetic (Bits)
open ImmutableReferenceSimulation
open PhysicalPrefixWrite (heap write exact_write)
open PhysicalPrefixRead (transfer)
open AddressedCompactReadback (query query_spec)
open PrefixStateStore (snapshot)

def span (h : Heap) := (h.map cellSize).sum

private theorem span_le {h : Heap} {w : ℕ} (fit : Heap.Bounded w h) :
    span h ≤ h.length*(2*w+3) := by
  induction h with
  | nil => simp [span]
  | cons a h ih =>
    have head := fit a (by simp)
    have tail := ih (fun b hb => fit b (by simp [hb]))
    have size : cellSize a ≤ 2*w+3 := by
      cases a <;> simp only [Cell.Bounded,cellSize] at head ⊢ <;> omega
    simp only [span,List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul] at tail ⊢
    omega

def limit {R : Type*} [Semiring R] (n : R) := heap n+3434+1+3

theorem image (fuel seen : Bits) {n : ℕ} (width : fuel.length+seen.length ≤ n) :
    ∃ s a b, write fuel seen = some s ∧ query s.state [] = some a ∧
      query a.state [true] = some b ∧ a.payload = some fuel ∧ b.payload = some seen ∧
      b.state.heap.length ≤ limit n ∧ span b.state.heap ≤ limit n*(2*limit n+3) ∧
      ∃ work, CopyHeapExec b.state.heap b.state.heap work ∧ work ≤ 10*(limit n+1)^2 := by
  obtain ⟨s,typed,written,ready,same,space,_⟩ := exact_write fuel seen width
  obtain ⟨a,l,first,av,again,more,added,_,_,_,_⟩ :=
    query_spec s.state typed (snapshot fuel seen) [] ready same
  obtain ⟨b,r,second,bv,final,last,extra,_,_,_,_⟩ :=
    query_spec a.state typed (snapshot fuel seen) [true] again same
  have size : b.state.heap.length ≤ limit n := by
    rw [last,more,List.length_append,List.length_append]
    exact Nat.add_le_add (Nat.add_le_add space added) extra
  have fit : Heap.Bounded b.state.heap.length b.state.heap := final.fits.2.2.2.1
  refine ⟨s,a,b,written,first,second,av,bv,size,(span_le fit).trans ?_,(copyHeap b.state.heap).2,?_,?_⟩
  · gcongr
  · simpa only [copyHeap_value] using copyHeap_exec b.state.heap
  · apply (copyHeap_bound fit).trans
    rw [pow_two,← Nat.mul_assoc]
    gcongr

end DirectedFlowCutGap.PhysicalPrefixHeap
