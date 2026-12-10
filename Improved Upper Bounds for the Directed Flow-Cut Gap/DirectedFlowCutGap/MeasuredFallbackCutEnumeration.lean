import DirectedFlowCutGap.StoredCorridorClosure
import DirectedFlowCutGap.RationalInstanceEdgeFactor
import DirectedFlowCutGap.ChargedEdgeThresholdDemands

/-! Use measured Boolean closure for each reached feasibility or
single-restoration check in the exact instance-factor cut inventory. -/
namespace DirectedFlowCutGap.MeasuredFallbackCutEnumeration

open BinaryFractionalWalkOracle (Adjacency graph)
open RationalEdgeThresholds (Weights demands)
open RationalExactEdgeOracle (Edge candidates)
open RationalEdgeDecomposition (originalWeight)
open BinaryRational (StoredBounded)

private def filterWithWork {α : Type} (check : α → Bool × Nat) : List α → List α × Nat
  | [] => ([],0)
  | a::tail =>
    let first := check a
    let rest := filterWithWork check tail
    (if first.1 then a::rest.1 else rest.1,first.2+rest.2+1)

private theorem filterWithWork_value {α : Type} (check : α → Bool × Nat) (xs : List α) :
    (filterWithWork check xs).1 = xs.filter (fun x => (check x).1) := by
  induction xs with
  | nil => rfl
  | cons a tail ih => simp only [filterWithWork,List.filter_cons,ih]

private theorem filterWithWork_paid {α : Type} (check : α → Bool × Nat) (xs : List α) (cap : Nat)
    (paid : ∀ x ∈ xs, (check x).2 ≤ cap) : (filterWithWork check xs).2 ≤ xs.length*(cap+1) := by
  induction xs with
  | nil => simp [filterWithWork]
  | cons x tail ih =>
    have first := paid x List.mem_cons_self
    have rest := ih (fun y seen => paid y (List.mem_cons_of_mem x seen))
    simp only [filterWithWork,List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

private def allWithWork {α : Type} (check : α → Bool × Nat) : List α → Bool × Nat
  | [] => (true,0)
  | a::tail =>
    let first := check a
    if first.1 then let rest := allWithWork check tail; (rest.1,first.2+rest.2+1)
    else (false,first.2+1)

private theorem allWithWork_value {α : Type} (check : α → Bool × Nat) (xs : List α) :
    (allWithWork check xs).1 = xs.all (fun x => (check x).1) := by
  induction xs with
  | nil => rfl
  | cons a tail ih =>
    cases found : (check a).1 <;> simp [allWithWork,found,ih]

private theorem allWithWork_paid {α : Type} (check : α → Bool × Nat) (xs : List α) (cap : Nat)
    (paid : ∀ x ∈ xs, (check x).2 ≤ cap) : (allWithWork check xs).2 ≤ xs.length*(cap+1) := by
  induction xs with
  | nil => simp [allWithWork]
  | cons x tail ih =>
    have first := paid x List.mem_cons_self
    have rest := ih (fun y seen => paid y (List.mem_cons_of_mem x seen))
    simp only [allWithWork,List.length_cons,Nat.add_mul,Nat.one_mul]
    split <;> dsimp only <;> omega

private def masks {n : Nat} (A : Adjacency n) (avoid : Finset (Edge n)) : List (Finset (Edge n)) :=
  let arcs := (RetainedTapeInput.allPairs n).filter fun e => A[e.1.val][e.2.val]
  let allowed := arcs.filter fun e => e ∉ avoid
  allowed.sublists.map List.toFinset

private theorem masks_length {n : Nat} (A : Adjacency n) (avoid : Finset (Edge n)) :
    (masks A avoid).length ≤ 2^(n*n) := by
  have count : (RetainedTapeInput.allPairs n).length=n*n := by simp [RetainedTapeInput.allPairs]
  simp only [masks,List.length_map,List.length_sublists]
  exact Nat.pow_le_pow_right (by decide) ((List.length_filter_le ..).trans ((List.length_filter_le ..).trans_eq count))

private theorem masks_edges {n : Nat} (A : Adjacency n) (avoid X : Finset (Edge n)) (seen : X ∈ masks A avoid) :
    X ⊆ graphEdges (graph A) := by
  intro e present
  obtain ⟨sub,fromAllowed,rfl⟩ := List.mem_map.mp seen
  have allowed := (List.mem_sublists.mp fromAllowed).subset (List.mem_toFinset.mp present)
  exact (mem_graphEdges (graph A) e).mpr ((List.mem_filter.mp (List.mem_filter.mp allowed).1).2)

private theorem accepted_eq {n : Nat} (A : Adjacency n) (w : Weights n) (avoid X : Finset (Edge n))
    (seen : X ∈ masks A avoid) : (StoredCorridorClosure.check A (demands A w) X).1 =
      RationalExactEdgeOracle.checkDemandCut A (demands A w) X := by
  apply Bool.eq_iff_iff.mpr
  rw [StoredCorridorClosure.check_value,RationalExactEdgeOracle.corridorFeasible_iff,
    RationalExactEdgeOracle.checkDemandCut_original_iff]
  exact ⟨fun cut => ⟨masks_edges A avoid X seen,cut⟩,And.right⟩

private def zeroArcs {n : Nat} (A : Adjacency n) (w : Weights n) : Finset (Edge n) :=
  Finset.univ.filter fun e => originalWeight A w e=0

private def restorations {n : Nat} (X : Finset (Edge n)) : List (Edge n) :=
  (RetainedTapeInput.allPairs n).filter fun e => e ∈ X

private def restorationCheck {n : Nat} (A : Adjacency n) (D : List (Edge n)) (X : Finset (Edge n)) : Bool × Nat :=
  allWithWork (fun e => let accepted := StoredCorridorClosure.check A D (X.erase e); (!accepted.1,accepted.2))
    (restorations X)

def build {n : Nat} (A : Adjacency n) (w : Weights n) : List (Finset (Edge n)) × Nat :=
  let ds := ChargedEdgeThresholdDemands.demands A w
  let reachable := filterWithWork (StoredCorridorClosure.check A ds.1) (masks A (zeroArcs A w))
  let minimal := filterWithWork (restorationCheck A ds.1) reachable.1
  (minimal.1,ds.2+reachable.2+minimal.2)

theorem build_value {n : Nat} (A : Adjacency n) (w : Weights n) :
    (build A w).1 = RationalInstanceEdgeFactor.supportedMinimalCutsLocal A w := by
  have checked : (filterWithWork (StoredCorridorClosure.check A (demands A w)) (masks A (zeroArcs A w))).1 =
      candidates A (demands A w) (zeroArcs A w) := by
    rw [filterWithWork_value]
    rw [RationalExactEdgeOracle.candidates,RationalExactEdgeOracle.checkCut_compiler_eq]
    change _ = (masks A (zeroArcs A w)).filter (RationalExactEdgeOracle.checkDemandCut A (demands A w))
    exact List.filter_congr (fun X seen => accepted_eq A w _ X seen)
  simp only [build,ChargedEdgeThresholdDemands.demands_value,checked,filterWithWork_value,restorationCheck,allWithWork_value,
    StoredCorridorClosure.check_value]
  rfl

def budget (n width demandCount : Nat) : Nat :=
  let each := StoredCorridorClosure.checkBudget n demandCount+1
  ChargedEdgeThresholdDemands.demandBudget n width+2^(n*n)*each+2^(n*n)*(n*n*each+1)

theorem build_paid {n width : Nat} (A : Adjacency n) (w : Weights n)
    (fit : ∀ s t : Fin n, StoredBounded w[s.val][t.val] width) :
    (build A w).2 ≤ budget n width (demands A w).length := by
  let D := (ChargedEdgeThresholdDemands.demands A w).1
  let raw := masks A (zeroArcs A w)
  let feasible := filterWithWork (StoredCorridorClosure.check A D) raw
  let cost := StoredCorridorClosure.checkBudget n D.length
  have listed := ChargedEdgeThresholdDemands.demands_paid A w fit
  have initial : feasible.2 ≤ raw.length*(cost+1) :=
    filterWithWork_paid _ _ _ (fun X _ => StoredCorridorClosure.check_paid A D X)
  have kept : feasible.1.length ≤ 2^(n*n) := by
    dsimp [feasible]
    rw [filterWithWork_value]
    exact (List.length_filter_le ..).trans (masks_length A _)
  have single (X) : (restorationCheck A D X).2 ≤ n*n*(cost+1) := by
    have count : (restorations X).length ≤ n*n := by
      have length : (RetainedTapeInput.allPairs n).length=n*n := by simp [RetainedTapeInput.allPairs]
      exact (List.length_filter_le ..).trans_eq length
    exact (allWithWork_paid (fun e => let accepted := StoredCorridorClosure.check A D (X.erase e); (!accepted.1,accepted.2))
      _ _ (fun e _ => StoredCorridorClosure.check_paid A D (X.erase e))).trans
      (Nat.mul_le_mul_right _ count)
  have done := filterWithWork_paid (restorationCheck A D) feasible.1 _ (fun X _ => single X)
  have size : D.length = (demands A w).length := congrArg List.length (ChargedEdgeThresholdDemands.demands_value A w)
  have total := Nat.add_le_add (Nat.add_le_add listed (initial.trans (Nat.mul_le_mul_right _ (masks_length A _))))
    (done.trans (Nat.mul_le_mul_right _ kept))
  change (build A w).2 ≤ ChargedEdgeThresholdDemands.demandBudget n width+
    2^(n*n)*(StoredCorridorClosure.checkBudget n (demands A w).length+1)+
    2^(n*n)*(n*n*(StoredCorridorClosure.checkBudget n (demands A w).length+1)+1)
  rwa [← size]

end DirectedFlowCutGap.MeasuredFallbackCutEnumeration
