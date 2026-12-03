import DirectedFlowCutGap.RationalEdgeDecomposition
import DirectedFlowCutGap.WeakCutExactMarginal
import DirectedFlowCutGap.RetainedTapeInput
import DirectedFlowCutGap.ShortcutInteriorReach

/-! An exhaustive exact rational cost oracle for the original edge demands.
It reuses the verified threshold algorithm to check the indicator of each
candidate cut. Its guarantee is at the original total weight. -/
namespace DirectedFlowCutGap.RationalExactEdgeOracle

open scoped NNRat NNReal BigOperators
open BinaryFractionalWalkOracle (Adjacency graph)
open RationalEdgeThresholds (Weights demands weights far far_iff)
open RationalEdgeDecomposition (Good originalWeight originalWeight_eq)

abbrev Edge (n : ℕ) := Fin n × Fin n

private def indicator {n : ℕ} (X : Finset (Edge n)) : Weights n :=
  Vector.ofFn fun s => Vector.ofFn fun t =>
    if (s,t) ∈ X then BinaryRational.one else BinaryRational.zero

private theorem indicator_eq {n : ℕ} (X : Finset (Edge n)) :
    weights (indicator X) = edgeCutIndicator X := by
  funext e
  obtain ⟨s,t⟩ := e
  by_cases he : (s,t) ∈ X <;>
    simp [indicator, he, weights, RationalEdgeThresholds.cost, BinaryFractionalWalkOracle.decodeCost,
      edgeCutIndicator]

private def checkCut {n : ℕ} (A : Adjacency n) (D : List (Edge n)) (X : Finset (Edge n)) : Bool :=
  decide (∀ e ∈ X, A[e.1.val][e.2.val] = true) &&
    D.all (far A (indicator X))

private theorem checkCut_iff {n : ℕ} (A : Adjacency n) (D : List (Edge n)) (X : Finset (Edge n)) :
    checkCut A D X = true ↔
      X ⊆ graphEdges (graph A) ∧ IsIntegralEdgeCut (graph A) X {e | e ∈ D} := by
  simp only [checkCut, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    isIntegralEdgeCut_iff_indicator, IsFractionalEdgeCut]
  constructor
  · rintro ⟨edges,cut⟩
    refine ⟨fun e he => (mem_graphEdges _ _).mpr (edges e he), fun s t h => ?_⟩
    have farPair := (far_iff A (indicator X) (s,t)).mp (cut (s,t) h)
    simpa only [indicator_eq,edgeThresholdDemands,Set.mem_ofPred_eq] using farPair
  · rintro ⟨edges,cut⟩
    refine ⟨fun e he => (mem_graphEdges _ _).mp (edges he), ?_⟩
    intro ⟨s,t⟩ h
    apply (far_iff A (indicator X) (s,t)).mpr
    simpa only [indicator_eq,edgeThresholdDemands,Set.mem_ofPred_eq] using cut s t h

private def residualAdjacency {n : Nat} (A : Adjacency n) (X : Finset (Edge n)) : Adjacency n :=
  Vector.ofFn fun s => Vector.ofFn fun t => A[s.val][t.val] && !(decide ((s,t) ∈ X))

private theorem residualAdjacency_value {n : Nat} (A : Adjacency n) (X : Finset (Edge n)) :
    graph (residualAdjacency A X) = edgeDeletedGraph (graph A) X := by
  ext s t
  change (residualAdjacency A X)[s.val][t.val] = true ↔ A[s.val][t.val] = true ∧ (s,t) ∉ X
  simp [residualAdjacency]

private def admitPivot {n : Nat} (previous : Adjacency n) (pivot : Fin n) : Adjacency n :=
  Vector.ofFn fun s => Vector.ofFn fun t =>
    previous[s.val][t.val] || (previous[s.val][pivot.val] && previous[pivot.val][t.val])

private theorem closureFold_value {n : Nat} (G : Digraph (Fin n)) (pivots : List (Fin n))
    (initial : Adjacency n) (permitted : Finset (Fin n))
    (ready : ∀ s t, initial[s.val][t.val] = true ↔ ShortcutInteriorReach.Reach G permitted s t) (s t : Fin n) :
    (pivots.foldl admitPivot initial)[s.val][t.val] = true ↔
      ShortcutInteriorReach.Reach G (pivots.foldl (fun seen pivot => insert pivot seen) permitted) s t := by
  induction pivots generalizing initial permitted with
  | nil => exact ready s t
  | cons p rest ih =>
    simp only [List.foldl_cons]
    apply ih
    intro u v
    simp only [admitPivot, Vector.getElem_ofFn, Bool.or_eq_true, Bool.and_eq_true, ready,
      ShortcutInteriorReach.insert_iff]

private theorem closureFold_seen {n : Nat} (pivots : List (Fin n)) (permitted : Finset (Fin n)) (v : Fin n) :
    v ∈ pivots.foldl (fun seen pivot => insert pivot seen) permitted ↔ v ∈ pivots ∨ v ∈ permitted := by
  induction pivots generalizing permitted with
  | nil => simp
  | cons u rest ih =>
    simp only [List.foldl_cons, ih, List.mem_cons, Finset.mem_insert]
    tauto

private def closureTable {n : Nat} (A : Adjacency n) (X : Finset (Edge n)) : Adjacency n :=
  (List.finRange n).foldl admitPivot (residualAdjacency A X)

private theorem closureTable_value {n : Nat} (A : Adjacency n) (X : Finset (Edge n))
    {s t : Fin n} (distinct : s ≠ t) :
    (closureTable A X)[s.val][t.val] = true ↔ Nonempty (SimplePath (edgeDeletedGraph (graph A) X) s t) := by
  have ready (u v : Fin n) :
      (residualAdjacency A X)[u.val][v.val] = true ↔
        ShortcutInteriorReach.Reach (edgeDeletedGraph (graph A) X) ∅ u v := by
    change (graph (residualAdjacency A X)).Adj u v ↔ _
    rw [ShortcutInteriorReach.empty_iff, residualAdjacency_value]
  have full : (List.finRange n).foldl (fun seen pivot => insert pivot seen) (∅ : Finset (Fin n)) = Finset.univ := by
    ext v
    simp [closureFold_seen]
  have unrestricted :
      ShortcutReachability.restricted (edgeDeletedGraph (graph A) X) Finset.univ s t =
        edgeDeletedGraph (graph A) X := by
    ext u v
    simp [ShortcutReachability.restricted]
  rw [closureTable, closureFold_value (edgeDeletedGraph (graph A) X) _ _ ∅ ready, full,
    ShortcutInteriorReach.restricted_iff distinct, unrestricted]

private def checkClosedDemands {n : Nat} (A : Adjacency n) (D : List (Edge n)) (X : Finset (Edge n)) : Bool :=
  if D.isEmpty then true else
    let closed := closureTable A X
    D.all fun (s,t) => decide (s ≠ t) && !closed[s.val][t.val]

private theorem checkClosedDemands_iff {n : Nat} (A : Adjacency n) (D : List (Edge n)) (X : Finset (Edge n)) :
    checkClosedDemands A D X = true ↔ IsIntegralEdgeCut (graph A) X {e | e ∈ D} := by
  cases D with
  | nil => simp [checkClosedDemands, IsIntegralEdgeCut]
  | cons first rest =>
    simp only [checkClosedDemands, List.isEmpty_cons, Bool.false_eq_true, ite_false,
      List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', IsIntegralEdgeCut]
    constructor
    · intro all s t demand
      obtain ⟨distinct, disconnected⟩ := all (s,t) demand
      exact (edgeCutsPair_iff_edgeDeletedGraph _ _ _ _).mpr (fun path => by
        have bit := (closureTable_value A X distinct).mpr path
        rw [disconnected] at bit
        exact Bool.noConfusion bit)
    · intro valid p member
      obtain ⟨s,t⟩ := p
      have cut := valid s t member
      have distinct : s ≠ t := fun same => by
        subst t
        exact not_edgeCutsPair_self _ _ _ cut
      refine ⟨distinct, ?_⟩
      cases observed : (closureTable A X)[s.val][t.val] with
      | false => rfl
      | true => exact False.elim ((edgeCutsPair_iff_edgeDeletedGraph _ _ _ _).mp cut
          ((closureTable_value A X distinct).mp observed))

private def checkCutClosure {n : Nat} (A : Adjacency n) (D : List (Edge n)) (X : Finset (Edge n)) : Bool :=
  decide (∀ e ∈ X, A[e.1.val][e.2.val] = true) && checkClosedDemands A D X

/-- Each reached candidate uses one Boolean closure of its residual graph
for all demands. Candidate feasibility and enumeration order are unchanged. -/
@[csimp] theorem checkCut_compiler_eq : @checkCut = @checkCutClosure := by
  funext n A D X
  apply Bool.eq_iff_iff.mpr
  rw [checkCut_iff]
  simp only [checkCutClosure, Bool.and_eq_true, decide_eq_true_eq, checkClosedDemands_iff]
  exact and_congr_left (fun _ => ⟨fun actual e member => (mem_graphEdges _ _).mp (actual member),
    fun actual e member => (mem_graphEdges _ _).mpr (actual e member)⟩)

/-- Check all listed demands with one residual Boolean closure. -/
def checkDemandCut {n : Nat} (A : Adjacency n) (D : List (Edge n)) (X : Finset (Edge n)) : Bool :=
  checkCutClosure A D X

theorem checkDemandCut_original_iff {n : Nat} (A : Adjacency n) (w : Weights n) (X : Finset (Edge n)) :
    checkDemandCut A (demands A w) X = true ↔ Good A w X := by
  rw [checkDemandCut, ← checkCut_compiler_eq]
  exact checkCut_iff A (demands A w) X

private def arcs {n : ℕ} (A : Adjacency n) : List (Edge n) :=
  (RetainedTapeInput.allPairs n).filter fun e => A[e.1.val][e.2.val]

private theorem mem_arcs {n : ℕ} (A : Adjacency n) (e : Edge n) :
    e ∈ arcs A ↔ e ∈ graphEdges (graph A) := by
  simp only [arcs,List.mem_filter,RetainedTapeInput.mem_allPairs,true_and,mem_graphEdges]
  rfl

def arcSet {n : ℕ} (A : Adjacency n) : Finset (Edge n) := (arcs A).toFinset

theorem arcSet_value {n : ℕ} (A : Adjacency n) : arcSet A=graphEdges (graph A) := by
  ext e
  simp only [arcSet,List.mem_toFinset,mem_arcs]

private def allowedArcs {n : ℕ} (A : Adjacency n) (avoid : Finset (Edge n)) : List (Edge n) :=
  (arcs A).filter fun e => e ∉ avoid

private theorem mem_allowedArcs {n : ℕ} (A : Adjacency n) (avoid : Finset (Edge n)) (e : Edge n) :
    e ∈ allowedArcs A avoid ↔ e ∈ graphEdges (graph A) ∧ e ∉ avoid := by
  simp only [allowedArcs,List.mem_filter,mem_arcs,decide_eq_true_eq]

def candidates {n : ℕ} (A : Adjacency n) (D : List (Edge n)) (avoid : Finset (Edge n)) :
    List (Finset (Edge n)) :=
  ((allowedArcs A avoid).sublists.map List.toFinset).filter (checkCut A D)

theorem mem_candidates {n : ℕ} (A : Adjacency n) (D : List (Edge n)) (X avoid : Finset (Edge n)) :
    X ∈ candidates A D avoid ↔ X ⊆ graphEdges (graph A) ∧ IsIntegralEdgeCut (graph A) X {e | e ∈ D} ∧
      Disjoint X avoid := by
  unfold candidates
  rw [List.mem_filter, checkCut_iff]
  constructor
  · rintro ⟨listed,arcs,cut⟩
    obtain ⟨ys,here,rfl⟩ := List.mem_map.mp listed
    exact ⟨arcs,cut,Finset.disjoint_left.mpr fun e he =>
      ((mem_allowedArcs A avoid e).mp ((List.mem_sublists.mp here).subset (List.mem_toFinset.mp he))).2⟩
  · rintro ⟨arcs,cut,apart⟩
    refine ⟨?_,arcs,cut⟩
    refine List.mem_map.mpr ⟨(allowedArcs A avoid).filter (fun e => e ∈ X),
      List.mem_sublists.mpr (List.filter_sublist ..), ?_⟩
    ext e
    simp only [List.mem_toFinset,List.mem_filter,decide_eq_true_eq]
    exact ⟨And.right, fun he => ⟨(mem_allowedArcs A avoid e).mpr
      ⟨arcs he,fun bad => Finset.disjoint_left.mp apart he bad⟩,he⟩⟩

/-- Exclude the designated arcs from candidate cuts while checking demands
in the original graph. -/
def selectAvoiding {n : ℕ} (A : Adjacency n) (D : List (Edge n)) (avoid : Finset (Edge n))
    (c : Edge n → ℚ≥0) : Option (Finset (Edge n)) :=
  (candidates A D avoid).minOn? fun X => ∑ e ∈ X, c e

private theorem sublists_starts_empty {α : Type*} (xs : List α) :
    ∃ tail, xs.sublists = [] :: tail := by
  induction xs with
  | nil => exact ⟨[], List.sublists_nil⟩
  | cons x xs ih =>
    obtain ⟨tail, first⟩ := ih
    rw [List.sublists_cons, first]
    exact ⟨[x] :: tail.flatMap (fun ys => [ys, x :: ys]), rfl⟩

private theorem selectAvoiding_eq_empty {n : ℕ} (A : Adjacency n) (D : List (Edge n))
    (avoid : Finset (Edge n)) (c : Edge n → ℚ≥0) (valid : checkCut A D ∅ = true) :
    selectAvoiding A D avoid c = some ∅ := by
  let fee (X : Finset (Edge n)) := ∑ e ∈ X, c e
  obtain ⟨tail, first⟩ := sublists_starts_empty (allowedArcs A avoid)
  have candidates_first : candidates A D avoid =
      ∅ :: (tail.map List.toFinset).filter (checkCut A D) := by
    simp [candidates, first, valid]
  have minimum (xs : List (Finset (Edge n))) : xs.foldl (minOn fee) ∅ = ∅ := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      have cheapest : fee ∅ ≤ fee x := by simp [fee]
      simpa only [List.foldl_cons, minOn_eq_left cheapest] using ih
  change (candidates A D avoid).minOn? fee = some ∅
  rw [candidates_first, List.minOn?_cons_eq_some_minOn]
  exact congrArg some (minimum _)

private def selectAvoidingEarly {n : ℕ} (A : Adjacency n) (D : List (Edge n))
    (avoid : Finset (Edge n)) (c : Edge n → ℚ≥0) : Option (Finset (Edge n)) :=
  if checkCutClosure A D ∅ then some ∅
  else (candidates A D avoid).minOn? fun X => ∑ e ∈ X, c e

/-- A feasible empty cut is the first zero-cost candidate, including when
other feasible cuts also have zero cost. Return it before enumerating subsets. -/
@[csimp] theorem selectAvoiding_compiler_eq : @selectAvoiding = @selectAvoidingEarly := by
  funext n A D avoid c
  unfold selectAvoidingEarly
  split
  · rename_i h
    exact selectAvoiding_eq_empty A D avoid c (by simpa only [checkCut_compiler_eq] using h)
  · rfl

theorem selectAvoiding_minimum {n : ℕ} (A : Adjacency n) (D : List (Edge n))
    (avoid : Finset (Edge n)) (c : Edge n → ℚ≥0) {Y : Finset (Edge n)}
    (edges : Y ⊆ graphEdges (graph A)) (valid : IsIntegralEdgeCut (graph A) Y {e | e ∈ D})
    (apart : Disjoint Y avoid) :
    ∃ X, selectAvoiding A D avoid c=some X ∧ X ⊆ graphEdges (graph A) ∧
      IsIntegralEdgeCut (graph A) X {e | e ∈ D} ∧ Disjoint X avoid ∧
      (∑ e ∈ X, c e) ≤ ∑ e ∈ Y, c e := by
  let fee (X : Finset (Edge n)) := ∑ e ∈ X, c e
  have present := (mem_candidates A D Y avoid).mpr ⟨edges,valid,apart⟩
  let h := List.ne_nil_of_mem present
  let X := (candidates A D avoid).minOn fee h
  have hx : X ∈ candidates A D avoid := List.minOn_mem
  obtain ⟨arcs,cuts,disjoint⟩ := (mem_candidates A D X avoid).mp hx
  exact ⟨X,List.minOn?_eq_some_minOn h,arcs,cuts,disjoint,List.apply_minOn_le_of_mem (f := fee) present⟩

/-- Returns a minimum cost valid edge cut whenever the demand list admits one. -/
def select {n : ℕ} (A : Adjacency n) (D : List (Edge n)) (c : Edge n → ℚ≥0) :
    Option (Finset (Edge n)) :=
  selectAvoiding A D ∅ c

theorem select_minimum {n : ℕ} (A : Adjacency n) (D : List (Edge n)) (c : Edge n → ℚ≥0)
    {Y : Finset (Edge n)} (edges : Y ⊆ graphEdges (graph A))
    (valid : IsIntegralEdgeCut (graph A) Y {e | e ∈ D}) :
    ∃ X, select A D c=some X ∧ X ⊆ graphEdges (graph A) ∧
      IsIntegralEdgeCut (graph A) X {e | e ∈ D} ∧ (∑ e ∈ X, c e) ≤ ∑ e ∈ Y, c e := by
  obtain ⟨X,chosen,arcs,cuts,_,paid⟩ :=
    selectAvoiding_minimum A D ∅ c edges valid (by simp)
  exact ⟨X,chosen,arcs,cuts,paid⟩

def run {n : ℕ} (A : Adjacency n) (w : Weights n) (c : Edge n → ℚ≥0) : Finset (Edge n) :=
  (select A (demands A w) c).getD ∅

theorem run_spec {n : ℕ} (A : Adjacency n) (w : Weights n) (c : Edge n → ℚ≥0)
    (k : ℚ≥0) (factor : HasEdgeRoundingFactor (graph A) (weights w) (k : ℝ)) :
    Good A w (run A w c) ∧ (∑ e ∈ run A w c, c e) ≤ k * ∑ e, c e * originalWeight A w e := by
  obtain ⟨Y,⟨edges,valid⟩,fee⟩ := factor.real_cost_round (fun e => (c e : ℝ)) (fun e => NNRat.cast_nonneg _)
  have demandCut : IsIntegralEdgeCut (graph A) Y {e | e ∈ demands A w} :=
    fun s t h => valid s t ((RationalEdgeThresholds.demands_iff A w _).mp h)
  obtain ⟨X,chosen,arcs,cuts,best⟩ := select_minimum A (demands A w) c edges demandCut
  have target : (∑ e ∈ Y, c e) ≤ k * ∑ e, c e * originalWeight A w e := by
    apply (NNRat.cast_le (K := ℝ)).mp
    simp only [NNRat.cast_mul,NNRat.cast_sum]
    have same (e : Edge n) : (originalWeight A w e : ℝ) =
        (actualEdgeWeight (graph A) (weights w) e : ℝ) :=
      congrArg (fun x : ℝ≥0 => (x : ℝ)) (originalWeight_eq A w e)
    simpa only [mwPotential,same] using fee
  rw [run,chosen,Option.getD_some]
  exact ⟨⟨arcs,cuts⟩,best.trans target⟩

/-- The exhaustive oracle realizes the exact bound at the original total. -/
theorem original_factor {n : ℕ} (A : Adjacency n) (w : Weights n) (c : Edge n → ℚ≥0) :
    let k := ExactFlowCutGap.efg n (totalEdgeWeight (graph A) (weights w))
    Good A w (run A w c) ∧
      (∑ e ∈ run A w c, c e) ≤ (k : ℚ≥0) * ∑ e, c e * originalWeight A w e := by
  let W := totalEdgeWeight (graph A) (weights w)
  let k := ExactFlowCutGap.efg n W
  apply run_spec A w c (k : ℚ≥0)
  simpa only [NNRat.cast_natCast] using ExactFlowCutGap.efg_bound n W (graph A) (weights w) rfl

end DirectedFlowCutGap.RationalExactEdgeOracle
