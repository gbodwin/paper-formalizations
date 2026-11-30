import DirectedFlowCutGap.EdgeFactorDegreeOrder
import Mathlib.Data.List.Sublists

/-! Generate loopless graph supports row by row. The previous row's
outdegree sets the minimum for the next row. -/
namespace DirectedFlowCutGap.EdgeFactorOrderedGeneration

open BinaryFractionalWalkOracle (Adjacency graph)
open EdgeFactorDegreeOrder (outDegree)
open RationalEdgeFactorRegions (Edge)

private def targets {n : ℕ} (source : Fin n) : List (Fin n) :=
  (List.finRange n).filter fun target => decide (target ≠ source)

private def supports {n : ℕ} : List (Fin n) → ℕ → List (List (Edge n))
  | [],_ => [[]]
  | source::rest,floor =>
    let allowed := targets source
    (List.range' floor (allowed.length+1-floor)).flatMap fun degree =>
      (allowed.sublistsLen degree).flatMap fun chosen =>
        (supports rest degree).map fun later => (chosen.map fun target => (source,target)) ++ later

def edgeLists (n : ℕ) : List (List (Edge n)) := supports (List.finRange n) 0

private def actualTargets {n : ℕ} (A : Adjacency n) (source : Fin n) : List (Fin n) :=
  (targets source).filter fun target => A[source.val][target.val]

private theorem mem_actualTargets {n : ℕ} (A : Adjacency n) (source target : Fin n)
    (loopless : ∀ v, ¬(graph A).Adj v v) :
    target ∈ actualTargets A source ↔ (graph A).Adj source target := by
  simp only [actualTargets,targets,List.mem_filter,List.mem_finRange,true_and,decide_eq_true_eq]
  refine ⟨And.right,fun edge => ⟨?_,edge⟩⟩
  intro equal
  subst target
  exact loopless source edge

private theorem actual_degree {n : ℕ} (A : Adjacency n) (source : Fin n)
    (loopless : ∀ v, ¬(graph A).Adj v v) :
    (actualTargets A source).length = outDegree A source := by
  have same : (actualTargets A source).toFinset =
      Finset.univ.filter (fun v : Fin n => A[source.val][v.val]) := by
    ext target
    simp only [List.mem_toFinset,Finset.mem_filter,Finset.mem_univ,true_and]
    exact mem_actualTargets A source target loopless
  have nodup : (actualTargets A source).Nodup := ((List.nodup_finRange n).filter _).filter _
  rw [outDegree,←same,List.toFinset_card_of_nodup nodup]

private def actualSupport {n : ℕ} (A : Adjacency n) (sources : List (Fin n)) : List (Edge n) :=
  sources.flatMap fun source => (actualTargets A source).map fun target => (source,target)

private theorem actualSupport_listed {n : ℕ} (A : Adjacency n) (sources : List (Fin n))
    (loopless : ∀ v, ¬(graph A).Adj v v) (monotone : Monotone (outDegree A))
    (ordered : sources.Pairwise (· ≤ ·)) (floor : ℕ) (above : ∀ v ∈ sources, floor ≤ outDegree A v) :
    actualSupport A sources ∈ supports sources floor := by
  induction sources generalizing floor with
  | nil => simp [actualSupport,supports]
  | cons source sources ih =>
    let degree := outDegree A source
    have sublist : List.Sublist (actualTargets A source) (targets source) := List.filter_sublist
    have chosen := actual_degree A source loopless
    have card : degree ≤ (targets source).length := by
      change outDegree A source ≤ (targets source).length
      rw [← chosen]
      exact sublist.length_le
    have lower : floor ≤ degree := above source (List.mem_cons_self ..)
    have next (v : Fin n) (member : v ∈ sources) : degree ≤ outDegree A v :=
      monotone ((List.pairwise_cons.mp ordered).1 v member)
    simp only [supports,List.mem_flatMap,List.mem_map]
    refine ⟨degree,List.mem_range'_1.mpr ⟨lower,by omega⟩,actualTargets A source,?_,
      actualSupport A sources, ih (List.pairwise_cons.mp ordered).2 degree next,rfl⟩
    exact List.mem_sublistsLen.mpr ⟨sublist,chosen⟩

theorem edgeLists_complete {n : ℕ} (A : Adjacency n)
    (loopless : ∀ v, ¬(graph A).Adj v v) (monotone : Monotone (outDegree A)) :
    ∃ edges ∈ edgeLists n, ∀ s t : Fin n, (s,t) ∈ edges ↔ (graph A).Adj s t := by
  refine ⟨actualSupport A (List.finRange n),
    actualSupport_listed A _ loopless monotone (List.pairwise_le_finRange n) 0 (fun _ _ => Nat.zero_le _),?_⟩
  intro s t
  simp only [actualSupport,List.mem_flatMap,List.mem_finRange,true_and,List.mem_map,Prod.mk.injEq]
  constructor
  · rintro ⟨_,_,connected,rfl,rfl⟩
    exact (mem_actualTargets A _ _ loopless).mp connected
  · intro connected
    exact ⟨s,t,(mem_actualTargets A s t loopless).mpr connected,rfl,rfl⟩

end DirectedFlowCutGap.EdgeFactorOrderedGeneration
