import DirectedFlowCutGap.AddressedShortcutMatrix
import DirectedFlowCutGap.EdgeFactorSearchDomain
import DirectedFlowCutGap.MeasuredDirectDemandMask

/-! Compute the light graph's reflexive reachability using only Boolean
closure. The resulting rows meet the corridor's exact reachability contract. -/
namespace DirectedFlowCutGap.AddressedReflexiveClosure

open BinaryFractionalWalkOracle (Adjacency adjacent graph)
open EncodedShortcutReachability (Input)
open MeasuredDirectDemandMask (table table_cell table_paid tableBudget labelEq labelEq_value
  labelEq_paid comparisonCap)

private def input {n : ℕ} (A : Adjacency n) : Input n :=
  ⟨A,Vector.replicate n true⟩

private def cell {n : ℕ} (closed : Adjacency n) (s t : Fin n) : Bool × ℕ :=
  let same := labelEq s t
  if same.1 then (true,same.2+2) else
    let reached := adjacent closed s t
    (reached.1,same.2+reached.2+3)

def run {n : ℕ} (A : Adjacency n) : Adjacency n × ℕ :=
  let closed := AddressedShortcutMatrix.runWithAddressedFlags (input A)
  let reflexive := table (cell closed.1)
  (reflexive.1,closed.2+reflexive.2+3)

private theorem closed_cell {n : ℕ} (A : Adjacency n) (s t : Fin n) :
    (AddressedShortcutMatrix.runWithAddressedFlags (input A)).1[s.val][t.val] = true ↔
      (s,t) ∈ (EdgeFactorSearchDomain.reachablePairs A).toFinset := by
  rw [AddressedShortcutMatrix.runWithAddressedFlags_matches,List.mem_toFinset]
  unfold EdgeFactorSearchDomain.reachablePairs
  rw [List.mem_filter]
  exact ⟨fun found => ⟨RationalEdgeFactorRegions.mem_pairs _,found⟩,And.right⟩

theorem run_exact {n : ℕ} (A : Adjacency n) (s t : Fin n) :
    (run A).1[s.val][t.val] = true ↔ s = t ∨
      (s,t) ∈ (EdgeFactorSearchDomain.reachablePairs A).toFinset := by
  unfold run
  dsimp only
  rw [table_cell]
  unfold cell
  dsimp only
  rw [labelEq_value]
  by_cases same : s = t
  · simp [same]
  · simp only [same,false_or]
    exact closed_cell A s t

def budget {R : Type*} [Semiring R] (n : R) : R :=
  AddressedShortcutMatrix.addressedFlagsBudget n + tableBudget n (comparisonCap n+21)+3

theorem run_paid {n : ℕ} (A : Adjacency n) : (run A).2 ≤ budget n := by
  let closed := AddressedShortcutMatrix.runWithAddressedFlags (input A)
  have closure := AddressedShortcutMatrix.runWithAddressedFlags_paid (input A)
  have work (s t : Fin n) : (cell closed.1 s t).2 ≤ comparisonCap n+21 := by
    have compare := labelEq_paid s t
    unfold cell
    dsimp only
    split
    · omega
    · simpa only [adjacent,EncodedArrayStorage.readCallback,Nat.reduceAdd,Nat.add_assoc] using
        Nat.add_le_add_right compare 21
  exact Nat.add_le_add_right (Nat.add_le_add closure (table_paid _ work)) 3

end DirectedFlowCutGap.AddressedReflexiveClosure
