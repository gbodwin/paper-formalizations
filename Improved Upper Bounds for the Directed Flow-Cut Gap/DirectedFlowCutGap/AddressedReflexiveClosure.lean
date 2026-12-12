import DirectedFlowCutGap.AddressedClosureRows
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

private def finish {n : ℕ} (closed : Adjacency n × ℕ) : Adjacency n × ℕ :=
  let reflexive := table (cell closed.1)
  (reflexive.1,closed.2+reflexive.2+3)

def run {n : ℕ} (A : Adjacency n) : Adjacency n × ℕ :=
  finish (AddressedShortcutMatrix.runWithAddressedFlags (input A))

def runRows {n : ℕ} (A : Adjacency n) : Adjacency n × ℕ :=
  finish (AddressedClosureRows.run (input A))

private theorem closed_cell {n : ℕ} (A : Adjacency n) (s t : Fin n) :
    (AddressedShortcutMatrix.runWithAddressedFlags (input A)).1[s.val][t.val] = true ↔
      (s,t) ∈ (EdgeFactorSearchDomain.reachablePairs A).toFinset := by
  rw [AddressedShortcutMatrix.runWithAddressedFlags_matches,List.mem_toFinset]
  unfold EdgeFactorSearchDomain.reachablePairs
  rw [List.mem_filter]
  exact ⟨fun found => ⟨RationalEdgeFactorRegions.mem_pairs _,found⟩,And.right⟩

private theorem finish_exact {n : ℕ} (A : Adjacency n) (closed : Adjacency n × ℕ) (s t : Fin n)
    (reachable : closed.1[s.val][t.val] = true ↔
      (s,t) ∈ (EdgeFactorSearchDomain.reachablePairs A).toFinset) :
    (finish closed).1[s.val][t.val] = true ↔ s = t ∨
      (s,t) ∈ (EdgeFactorSearchDomain.reachablePairs A).toFinset := by
  unfold finish
  dsimp only
  rw [table_cell]
  unfold cell
  dsimp only
  rw [labelEq_value]
  by_cases same : s = t
  · simp [same]
  · simp only [same,false_or]
    exact reachable

theorem run_exact {n : ℕ} (A : Adjacency n) (s t : Fin n) :
    (run A).1[s.val][t.val] = true ↔ s = t ∨
      (s,t) ∈ (EdgeFactorSearchDomain.reachablePairs A).toFinset :=
  finish_exact A _ s t (closed_cell A s t)

theorem runRows_exact {n : ℕ} (A : Adjacency n) (s t : Fin n) :
    (runRows A).1[s.val][t.val] = true ↔ s = t ∨
      (s,t) ∈ (EdgeFactorSearchDomain.reachablePairs A).toFinset := by
  apply finish_exact A _ s t
  rw [AddressedClosureRows.run_value,← ClosedShortcutMatrix.run_value,
    ← AddressedShortcutMatrix.runWithAddressedFlags_matches]
  exact closed_cell A s t

def budget {R : Type*} [Semiring R] (n : R) : R :=
  AddressedShortcutMatrix.addressedFlagsBudget n + tableBudget n (comparisonCap n+21)+3

def rowsBudget {R : Type*} [Semiring R] (n : R) : R :=
  AddressedClosureRows.budget n + tableBudget n (comparisonCap n+21)+3

private theorem finish_paid {n cap : ℕ} (closed : Adjacency n × ℕ) (closure : closed.2 ≤ cap) :
    (finish closed).2 ≤ cap + tableBudget n (comparisonCap n+21)+3 := by
  have work (s t : Fin n) : (cell closed.1 s t).2 ≤ comparisonCap n+21 := by
    have compare := labelEq_paid s t
    unfold cell
    dsimp only
    split
    · omega
    · simpa only [adjacent,EncodedArrayStorage.readCallback,Nat.reduceAdd,Nat.add_assoc] using
        Nat.add_le_add_right compare 21
  exact Nat.add_le_add_right (Nat.add_le_add closure (table_paid _ work)) 3

theorem run_paid {n : ℕ} (A : Adjacency n) : (run A).2 ≤ budget n :=
  finish_paid _ (AddressedShortcutMatrix.runWithAddressedFlags_paid (input A))

theorem runRows_paid {n : ℕ} (A : Adjacency n) : (runRows A).2 ≤ rowsBudget n :=
  finish_paid _ (AddressedClosureRows.run_paid (input A))

end DirectedFlowCutGap.AddressedReflexiveClosure
