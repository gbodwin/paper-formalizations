import DirectedFlowCutGap.MeasuredDirectDemandMask

/-! Check all demands against the single charged closure of the graph
remaining after the compulsory arcs are removed. -/
namespace DirectedFlowCutGap.MeasuredDirectDemandClosure

open BinaryFractionalWalkOracle (Adjacency graph adjacent)
open RationalExactEdgeOracle (Edge)
open RetainedGridState (PairFlags)
open EncodedShortcutReachability (Input)
open EncodedSequenceAccess (Value)
open MeasuredDirectDemandMask (table table_cell tableBudget table_paid labelEq labelEq_value labelEq_paid comparisonCap)

private def eraseCell {n : Nat} (A removed : Adjacency n) (s t : Fin n) : Bool × Nat :=
  let before := adjacent A s t
  let dropped := adjacent removed s t
  (before.1 && !dropped.1,before.2+dropped.2+4)

def residual {n : Nat} (A : Adjacency n) (removed : PairFlags n) : Adjacency n × Nat :=
  table (eraseCell A removed)

theorem residual_graph {n : Nat} (A : Adjacency n) (X : Finset (Edge n)) :
    graph (residual A (DirectDemandWire.mask X)).1 = edgeDeletedGraph (graph A) X := by
  ext s t
  change (table (eraseCell A (DirectDemandWire.mask X))).1[s.val][t.val] = true ↔
    A[s.val][t.val] = true ∧ (s,t) ∉ X
  rw [table_cell]
  simp [eraseCell,adjacent,EncodedArrayStorage.readCallback,DirectDemandWire.mask]

theorem residual_paid {n : Nat} (A : Adjacency n) (removed : PairFlags n) :
    (residual A removed).2 ≤ tableBudget n 40 :=
  table_paid _ (fun _ _ => le_rfl)

private def input {n : Nat} (A : Adjacency n) : Input n :=
  ⟨A,Vector.replicate n true⟩

private theorem closure_value {n : Nat} (A : Adjacency n) (s t : Fin n) :
    (ClosedShortcutMatrix.run (input A)).1[s.val][t.val] = true ↔
      s ≠ t ∧ Nonempty (SimplePath (graph A) s t) := by
  let D := input A
  have all : D.removedSet = Finset.univ := by
    ext v
    simp only [D,input,Input.mem_removedSet,Vector.getElem_replicate,Finset.mem_univ]
  have full : ShortcutReachability.restricted D.graph D.removedSet s t = D.graph := by
    ext u v
    simp [ShortcutReachability.restricted,all]
  have same : D.graph = graph A := rfl
  rw [ClosedShortcutMatrix.run_cell,Input.materialize_cell,Input.shortcut_true,full,same]

private def checkPairs {n : Nat} (bank : Value) : List (Edge n) → Bool × Nat
  | [] => (true,1)
  | (s,t)::rest =>
    let same := labelEq s t
    let connected := ClosedBooleanMatrix.read bank s t
    if !same.1 && !connected.1 then
      let checked := checkPairs bank rest
      (checked.1,same.2+connected.2+checked.2+4)
    else (false,same.2+connected.2+4)

private theorem checkPairs_value {n : Nat} (C : PairFlags n) (D : List (Edge n)) :
    (checkPairs (ClosedBooleanMatrix.encode C).1 D).1 = true ↔
      ∀ p ∈ D, p.1 ≠ p.2 ∧ C[p.1.val][p.2.val] = false := by
  induction D with
  | nil => simp [checkPairs]
  | cons p rest ih =>
    obtain ⟨s,t⟩ := p
    simp only [checkPairs,labelEq_value,ClosedBooleanMatrix.read_value,
      List.forall_mem_cons]
    split
    · rename_i yes
      simp at yes
      simp [yes,ih]
    · rename_i no
      simp at no
      simp only [Bool.false_eq_true,false_iff]
      rintro ⟨⟨different,unreachable⟩,_⟩
      have reachable := no different
      rw [unreachable] at reachable
      contradiction

private theorem checkPairs_paid {n : Nat} (C : PairFlags n) (D : List (Edge n)) :
    (checkPairs (ClosedBooleanMatrix.encode C).1 D).2 ≤
      D.length*(comparisonCap n+ClosedBooleanMatrix.readBudget n+4)+1 := by
  induction D with
  | nil => simp [checkPairs]
  | cons p rest ih =>
    obtain ⟨s,t⟩ := p
    have eqPaid := labelEq_paid s t
    have look := ClosedBooleanMatrix.read_paid C s t
    simp only [checkPairs,List.length_cons,Nat.add_mul,Nat.one_mul]
    split <;> omega

def checks {n : Nat} (A : Adjacency n) (D : List (Edge n)) (removed : PairFlags n) : Bool × Nat :=
  let intact := residual A removed
  let closed := ClosedShortcutMatrix.run (input intact.1)
  let stored := ClosedBooleanMatrix.encode closed.1
  let guarded := checkPairs stored.1 D
  (guarded.1,intact.2+closed.2+stored.2+guarded.2+4)

theorem checks_value {n : Nat} (A : Adjacency n) (D : List (Edge n)) (X : Finset (Edge n)) :
    (checks A D (DirectDemandWire.mask X)).1 = true ↔
      IsIntegralEdgeCut (graph A) X {e | e ∈ D} := by
  simp only [checks,checkPairs_value]
  have path {s t : Fin n} (separate : s ≠ t) :
      (ClosedShortcutMatrix.run (input (residual A (DirectDemandWire.mask X)).1)).1[s.val][t.val] = false ↔
        EdgeCutsPair (graph A) X s t := by
    let R := (residual A (DirectDemandWire.mask X)).1
    let bit := (ClosedShortcutMatrix.run (input R)).1[s.val][t.val]
    have connected : bit = true ↔ Nonempty (SimplePath (edgeDeletedGraph (graph A) X) s t) := by
      unfold bit
      rw [closure_value]
      rw [residual_graph A X]
      exact ⟨fun reached => reached.2,fun reached => ⟨separate,reached⟩⟩
    rw [edgeCutsPair_iff_edgeDeletedGraph, ← connected]
    change bit = false ↔ ¬ bit = true
    generalize bit = observed
    cases observed <;> decide
  constructor
  · intro all s t demand
    have yes := all (s,t) demand
    exact (path yes.1).mp yes.2
  · intro feasible e demand
    obtain ⟨s,t⟩ := e
    have separated := feasible s t demand
    have distinct : s ≠ t := by
      rintro rfl
      exact not_edgeCutsPair_self _ _ _ separated
    exact ⟨distinct,(path distinct).mpr separated⟩

def checksBudget {R : Type*} [Semiring R] (vertices demands : R) : R :=
  tableBudget vertices 40+ClosedShortcutMatrix.budget vertices+
    ClosedBooleanMatrix.encodeBudget vertices+
    (demands*(comparisonCap vertices+ClosedBooleanMatrix.readBudget vertices+4)+1)+4

theorem checks_paid {n : Nat} (A : Adjacency n) (D : List (Edge n)) (removed : PairFlags n) :
    (checks A D removed).2 ≤ checksBudget n D.length := by
  have residue := residual_paid A removed
  let initial := input (residual A removed).1
  let C := (ClosedShortcutMatrix.run initial).1
  have close := ClosedShortcutMatrix.run_paid initial
  have pack := ClosedBooleanMatrix.encode_paid C
  have query := checkPairs_paid C D
  unfold checks checksBudget
  dsimp only [initial,C] at close pack query ⊢
  omega

end DirectedFlowCutGap.MeasuredDirectDemandClosure
