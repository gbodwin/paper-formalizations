import DirectedFlowCutGap.RationalEdgeDecomposition
import DirectedFlowCutGap.WeakCutExactMarginal
import DirectedFlowCutGap.RetainedTapeInput
import DirectedFlowCutGap.ShortcutInteriorReach
import DirectedFlowCutGap.RationalDemandPathCorridor
import Mathlib.Data.List.Sublists
import DirectedFlowCutGap.OrderedCutFilters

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

theorem candidates_length_le {n : Nat} (A : Adjacency n) (D : List (Edge n)) (avoid : Finset (Edge n)) :
    (candidates A D avoid).length ≤ 2^(n*n) := by
  have ambient : (RetainedTapeInput.allPairs n).length = n*n := by simp [RetainedTapeInput.allPairs]
  have arcCount : (arcs A).length ≤ n*n :=
    (List.length_filter_le _ _).trans_eq ambient
  have allowedCount : (allowedArcs A avoid).length ≤ n*n :=
    (List.length_filter_le _ _).trans arcCount
  unfold candidates
  refine (List.length_filter_le _ _).trans ?_
  rw [List.length_map,List.length_sublists]
  exact Nat.pow_le_pow_right (by decide) allowedCount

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

/-- Read arcs in reverse enumeration order. An entire block of subsets is
infeasible when its largest possible cut is infeasible. -/
private def greedyFirstCut {α : Type*} [DecidableEq α] (accept : Finset α → Bool)
    (chosen : Finset α) : List α → Finset α
  | [] => chosen
  | a :: openArcs =>
      if accept (chosen ∪ openArcs.toFinset) then greedyFirstCut accept chosen openArcs
      else greedyFirstCut accept (insert a chosen) openArcs

private theorem greedyFirstCut_eq_find {α : Type*} [DecidableEq α] (accept : Finset α → Bool)
    (monotone : ∀ ⦃X Y : Finset α⦄, X ⊆ Y → accept X = true → accept Y = true)
    (reverseArcs : List α) (chosen : Finset α) (feasible : accept (chosen ∪ reverseArcs.toFinset) = true) :
    (reverseArcs.reverse.sublists.map fun ys => chosen ∪ ys.toFinset).find? accept =
      some (greedyFirstCut accept chosen reverseArcs) := by
  induction reverseArcs generalizing chosen with
  | nil =>
    have chosenOK : accept chosen = true := by simpa using feasible
    simp [greedyFirstCut, chosenOK]
  | cons a rest ih =>
    have appendLast (ys : List α) : chosen ∪ (ys ++ [a]).toFinset = insert a chosen ∪ ys.toFinset := by
      ext e
      simp [List.toFinset_append]
    have full : chosen ∪ (a :: rest).toFinset = insert a chosen ∪ rest.toFinset := by
      ext e
      simp
    have includeOK : accept (insert a chosen ∪ rest.toFinset) = true := by rwa [full] at feasible
    simp only [List.reverse_cons, List.sublists_concat, List.map_append, List.map_map,
      Function.comp_def, appendLast, List.find?_append, greedyFirstCut]
    by_cases skipOK : accept (chosen ∪ rest.toFinset) = true
    · simp [skipOK, ih chosen skipOK]
    · have none :
          (rest.reverse.sublists.map fun ys => chosen ∪ ys.toFinset).find? accept = none := by
        apply List.find?_eq_none.mpr
        intro X hx valid
        obtain ⟨ys, included, rfl⟩ := List.mem_map.mp hx
        apply skipOK (monotone ?_ valid)
        apply Finset.union_subset_union (Finset.Subset.refl _)
        intro e inSubset
        exact List.mem_toFinset.mpr
          (List.mem_reverse.mp ((List.mem_sublists.mp included).subset (List.mem_toFinset.mp inSubset)))
      rw [ite_eq_right skipOK, none, Option.none_or]
      exact ih (insert a chosen) includeOK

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

private theorem filter_sublists_all {α : Type*} (allow : α → Bool) (xs : List α) :
    xs.sublists.filter (fun ys => ys.all allow) = (xs.filter allow).sublists := by
  induction xs using List.reverseRecOn with
  | nil => simp
  | append_singleton xs a ih =>
    by_cases good : allow a = true
    · simp [List.sublists_concat, List.filter_map, Function.comp_def, good, ih]
    · have bad : allow a = false := Bool.eq_false_of_not_eq_true good
      simp [List.sublists_concat, List.filter_map, Function.comp_def, bad, ih]

private theorem minOn?_eq_first_zero {α : Type*} (fee : α → ℚ≥0) (xs : List α) {x : α}
    (found : xs.find? (fun y => decide (fee y = 0)) = some x) :
    xs.minOn? fee = some x := by
  induction xs with
  | nil => simp at found
  | cons y ys ih =>
    by_cases free : fee y = 0
    · have same : y = x := by simpa [free] using found
      subst x
      rw [List.minOn?_cons]
      cases ys.minOn? fee with
      | none => rfl
      | some z =>
        have cheapest : fee y ≤ fee z := by simp [free]
        simp [minOn_eq_left cheapest]
    · have tail : ys.find? (fun z => decide (fee z = 0)) = some x := by simpa [free] using found
      have zero : fee x = 0 := by
        exact of_decide_eq_true (List.find?_some (p := fun z => decide (fee z = 0)) tail)
      rw [List.minOn?_cons, ih tail]
      simp [minOn_eq_right_of_lt (by simpa [zero] using (pos_iff_ne_zero.mpr free) : fee x < fee y)]

private def zeroPriceArcs {n : ℕ} (A : Adjacency n) (avoid : Finset (Edge n)) (c : Edge n → ℚ≥0) :
    List (Edge n) :=
  (allowedArcs A avoid).filter fun e => decide (c e = 0)

private theorem first_zeroPrice_iff {n : ℕ} (c : Edge n → ℚ≥0) (ys : List (Edge n)) :
    decide ((∑ e ∈ ys.toFinset, c e) = 0) = ys.all (fun e => decide (c e = 0)) := by
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq, List.all_eq_true, ← List.mem_toFinset]
  exact Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => zero_le)

private theorem checkCut_eq_closed_of_candidate {n : Nat} (A : Adjacency n)
    (D : List (Edge n)) (avoid X : Finset (Edge n)) (permits : X ⊆ (allowedArcs A avoid).toFinset) :
    checkCut A D X = checkClosedDemands A D X := by
  have arcs : ∀ e ∈ X, A[e.1.val][e.2.val] = true := by
    intro e member
    have permitted := List.mem_toFinset.mp (permits member)
    exact (mem_graphEdges _ _).mp ((mem_allowedArcs A avoid e).mp permitted).1
  simp only [checkCut_compiler_eq, checkCutClosure, decide_eq_true arcs, Bool.true_and]

private theorem first_free_cut_search {n : ℕ} (A : Adjacency n) (D : List (Edge n))
    (avoid : Finset (Edge n)) (c : Edge n → ℚ≥0) :
    (candidates A D avoid).find? (fun X => decide ((∑ e ∈ X, c e) = 0)) =
      ((zeroPriceArcs A avoid c).sublists.map List.toFinset).find? (checkClosedDemands A D) := by
  unfold candidates
  rw [List.find?_filter, List.find?_map, List.find?_map]
  have rearrange :
      (fun (ys : List (Edge n)) => decide
        (checkCut A D ys.toFinset ∧ decide ((∑ e ∈ ys.toFinset, c e) = 0))) =
      (fun ys => decide (ys.all (fun e => decide (c e = 0)) ∧ checkCut A D ys.toFinset)) := by
    funext ys
    rw [first_zeroPrice_iff]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    exact and_comm
  simp only [Function.comp_def]
  rw [rearrange, ← List.find?_filter, filter_sublists_all]
  congr 1
  apply List.find?_congr
  intro ys included
  apply checkCut_eq_closed_of_candidate A D avoid
  intro e member
  have selected := (List.mem_sublists.mp included).subset (List.mem_toFinset.mp member)
  exact List.mem_toFinset.mpr (List.mem_filter.mp selected).1

private theorem checkClosedDemands_mono {n : ℕ} (A : Adjacency n) (D : List (Edge n))
    {X Y : Finset (Edge n)} (sub : X ⊆ Y) (valid : checkClosedDemands A D X = true) :
    checkClosedDemands A D Y = true := by
  rw [checkClosedDemands_iff] at valid ⊢
  intro s t demand path
  obtain ⟨e, along, selected⟩ := valid s t demand path
  exact ⟨e, along, sub selected⟩

/-- In the zero-price case, greedy pruning returns the exact same first
minimum as exhaustive candidate enumeration. -/
theorem selectAvoiding_eq_first_free_cut {n : ℕ} (A : Adjacency n) (D : List (Edge n))
    (avoid : Finset (Edge n)) (c : Edge n → ℚ≥0)
    (possible : checkClosedDemands A D (zeroPriceArcs A avoid c).toFinset = true) :
    selectAvoiding A D avoid c =
      some (greedyFirstCut (checkClosedDemands A D) ∅ (zeroPriceArcs A avoid c).reverse) := by
  have same := greedyFirstCut_eq_find (checkClosedDemands A D) (fun _ _ sub valid => checkClosedDemands_mono A D sub valid)
    (zeroPriceArcs A avoid c).reverse ∅ (by simpa using possible)
  apply minOn?_eq_first_zero
  rw [first_free_cut_search]
  simpa using same

/-- If even the full allowed arc set fails to cut a demand, every
allowed subset fails. -/
theorem selectAvoiding_eq_none_of_full_not_cut {n : ℕ} (A : Adjacency n) (D : List (Edge n))
    (avoid : Finset (Edge n)) (c : Edge n → ℚ≥0)
    (infeasible : ¬ checkClosedDemands A D (allowedArcs A avoid).toFinset = true) :
    selectAvoiding A D avoid c = none := by
  have empty : candidates A D avoid = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro X member
    obtain ⟨actual, valid, apart⟩ := (mem_candidates A D X avoid).mp member
    have included : X ⊆ (allowedArcs A avoid).toFinset := by
      intro e he
      exact List.mem_toFinset.mpr ((mem_allowedArcs A avoid e).mpr
        ⟨actual he, fun excluded => Finset.disjoint_left.mp apart he excluded⟩)
    exact infeasible (checkClosedDemands_mono A D included ((checkClosedDemands_iff A D X).mpr valid))
  simp [selectAvoiding,empty]

private def pruneCutTree {α : Type*} [DecidableEq α] (accept : Finset α → Bool)
    (fee : Finset α → ℚ≥0) (chosen : Finset α) : List α → Option (Finset α)
  | [] => if accept chosen then some chosen else none
  | a :: rest =>
    if accept chosen then some chosen
    else if accept (chosen ∪ (a :: rest).toFinset) then
      (pruneCutTree accept fee chosen rest).merge (minOn fee)
        (pruneCutTree accept fee (insert a chosen) rest)
    else none

private theorem pruneCutTree_eq_minOn {α : Type*} [DecidableEq α]
    (accept : Finset α → Bool) (fee : Finset α → ℚ≥0)
    (acceptMono : ∀ ⦃X Y : Finset α⦄, X ⊆ Y → accept X = true → accept Y = true)
    (feeMono : Monotone fee) (reverseArcs : List α) (chosen : Finset α) :
    pruneCutTree accept fee chosen reverseArcs =
      ((reverseArcs.reverse.sublists.map fun ys => chosen ∪ ys.toFinset).filter accept).minOn? fee := by
  induction reverseArcs generalizing chosen with
  | nil => cases h : accept chosen <;> simp [pruneCutTree,h]
  | cons a rest ih =>
    unfold pruneCutTree
    by_cases already : accept chosen = true
    · rw [ite_eq_left already]
      obtain ⟨tail, first⟩ := sublists_starts_empty (a :: rest).reverse
      rw [first]
      have firstFiltered :
          (List.map (fun ys : List α => chosen ∪ ys.toFinset) ([] :: tail)).filter accept =
            chosen :: (tail.map fun ys => chosen ∪ ys.toFinset).filter accept := by simp [already]
      rw [firstFiltered, List.minOn?_cons]
      cases found : ((tail.map fun ys => chosen ∪ ys.toFinset).filter accept).minOn? fee with
      | none => rfl
      | some other =>
        have member := List.minOn?_mem found
        obtain ⟨ys, _, rfl⟩ := List.mem_map.mp (List.mem_filter.mp member).1
        have price := feeMono (Finset.subset_union_left : chosen ⊆ chosen ∪ ys.toFinset)
        simp [minOn_eq_left price]
    rw [ite_eq_right already]
    by_cases possible : accept (chosen ∪ (a :: rest).toFinset) = true
    · rw [ite_eq_left possible, ih chosen, ih (insert a chosen)]
      have appendLast (ys : List α) : chosen ∪ (ys ++ [a]).toFinset = insert a chosen ∪ ys.toFinset := by
        ext e
        simp [List.toFinset_append]
      rw [List.reverse_cons, List.sublists_concat, List.map_append, List.filter_append, List.minOn?_append]
      simp only [List.map_map, Function.comp_def, appendLast]
    · rw [ite_eq_right possible]
      have noCandidate :
          ((a :: rest).reverse.sublists.map fun ys => chosen ∪ ys.toFinset).filter accept = [] := by
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro Z member
        obtain ⟨ys, listed, rfl⟩ := List.mem_map.mp (List.mem_filter.mp member).1
        have subset : chosen ∪ ys.toFinset ⊆ chosen ∪ (a :: rest).toFinset := by
          apply Finset.union_subset_union (Finset.Subset.refl _)
          intro e included
          exact List.mem_toFinset.mpr
            (List.mem_reverse.mp ((List.mem_sublists.mp listed).subset (List.mem_toFinset.mp included)))
        exact possible (acceptMono subset (List.mem_filter.mp member).2)
      rw [noCandidate, List.minOn?_nil]

theorem selectAvoiding_eq_pruned_tree {n : Nat} (A : Adjacency n) (D : List (Edge n))
    (avoid : Finset (Edge n)) (c : Edge n → ℚ≥0) :
    selectAvoiding A D avoid c =
      pruneCutTree (checkClosedDemands A D) (fun X => ∑ e ∈ X, c e) ∅ (allowedArcs A avoid).reverse := by
  have sameCuts : candidates A D avoid =
      ((allowedArcs A avoid).sublists.map List.toFinset).filter (checkClosedDemands A D) := by
    unfold candidates
    apply List.filter_congr
    intro X listed
    obtain ⟨ys, here, rfl⟩ := List.mem_map.mp listed
    apply checkCut_eq_closed_of_candidate A D avoid
    intro e member
    exact List.mem_toFinset.mpr ((List.mem_sublists.mp here).subset (List.mem_toFinset.mp member))
  let fee (X : Finset (Edge n)) := ∑ e ∈ X, c e
  have feesMono : Monotone fee := fun _ _ sub => Finset.sum_le_sum_of_subset sub
  have exactTree := pruneCutTree_eq_minOn (checkClosedDemands A D) fee
    (fun _ _ sub valid => checkClosedDemands_mono A D sub valid) feesMono (allowedArcs A avoid).reverse ∅
  simpa only [selectAvoiding, sameCuts, List.reverse_reverse, Finset.empty_union] using exactTree.symm

private def incumbentBounds {α : Type*} (fee : Finset α → ℚ≥0)
    (chosen : Finset α) (incumbent : Option (Finset α)) : Bool :=
  incumbent.any (fun best => decide (fee best ≤ fee chosen))

/-- The incumbent precedes every cut in this branch. On equal prices the
incumbent wins. Required arcs strengthen the lower price bound. -/
private def pruneCutTreeWithRequired {α : Type*} [DecidableEq α] (accept : Finset α → Bool)
    (fee : Finset α → ℚ≥0) (required chosen : Finset α) (incumbent : Option (Finset α)) :
    List α → Option (Finset α)
  | [] =>
    if incumbentBounds fee (chosen ∪ required) incumbent then incumbent
    else if accept chosen then some chosen else incumbent
  | a :: rest =>
    if incumbentBounds fee (chosen ∪ required) incumbent then incumbent
    else if accept chosen then some chosen
    else if accept (chosen ∪ (a :: rest).toFinset) then
      let earlier := pruneCutTreeWithRequired accept fee required chosen incumbent rest
      pruneCutTreeWithRequired accept fee required (insert a chosen) earlier rest
    else incumbent

private def pruneCutTreeWithIncumbent {α : Type*} [DecidableEq α] (accept : Finset α → Bool)
    (fee : Finset α → ℚ≥0) (chosen : Finset α) (incumbent : Option (Finset α))
    (arcs : List α) : Option (Finset α) :=
  pruneCutTreeWithRequired accept fee ∅ chosen incumbent arcs

private theorem merge_minOn_assoc {α : Type*} (fee : α → ℚ≥0) (x y z : Option α) :
    (x.merge (minOn fee) y).merge (minOn fee) z =
      x.merge (minOn fee) (y.merge (minOn fee) z) := by
  cases x <;> cases y <;> cases z <;> simp [Option.merge, minOn_assoc]

private theorem merge_incumbent_superset {α : Type*} (fee : Finset α → ℚ≥0)
    (feeMono : Monotone fee) (chosen : Finset α) (incumbent result : Option (Finset α))
    (bound : incumbentBounds fee chosen incumbent = true)
    (supersets : ∀ cut, result = some cut → chosen ⊆ cut) :
    incumbent.merge (minOn fee) result = incumbent := by
  cases incumbent with
  | none => simp [incumbentBounds] at bound
  | some best =>
    cases result with
    | none => rfl
    | some cut =>
      have bestLe : fee best ≤ fee chosen := by simpa [incumbentBounds] using bound
      simp [Option.merge, minOn_eq_left (bestLe.trans (feeMono (supersets cut rfl)))]

private theorem merge_incumbent_chosen {α : Type*} (fee : Finset α → ℚ≥0)
    (chosen : Finset α) (incumbent : Option (Finset α))
    (bound : ¬ incumbentBounds fee chosen incumbent = true) :
    incumbent.merge (minOn fee) (some chosen) = some chosen := by
  cases incumbent with
  | none => rfl
  | some best =>
    have better : ¬ fee best ≤ fee chosen := by simpa [incumbentBounds] using bound
    simp [Option.merge, minOn_eq_right better]

private theorem pruneCutTree_result_spec {α : Type*} [DecidableEq α]
    (accept : Finset α → Bool) (fee : Finset α → ℚ≥0)
    (acceptMono : ∀ ⦃X Y : Finset α⦄, X ⊆ Y → accept X = true → accept Y = true)
    (feeMono : Monotone fee) (arcs : List α) (chosen cut : Finset α)
    (result : pruneCutTree accept fee chosen arcs = some cut) :
    chosen ⊆ cut ∧ accept cut = true := by
  rw [pruneCutTree_eq_minOn accept fee acceptMono feeMono] at result
  obtain ⟨member, valid⟩ := List.mem_filter.mp (List.minOn?_mem result)
  refine ⟨?_,valid⟩
  obtain ⟨ys,_,rfl⟩ := List.mem_map.mp member
  exact Finset.subset_union_left

private theorem pruneCutTreeWithRequired_eq_merge {α : Type*} [DecidableEq α]
    (accept : Finset α → Bool) (fee : Finset α → ℚ≥0)
    (acceptMono : ∀ ⦃X Y : Finset α⦄, X ⊆ Y → accept X = true → accept Y = true)
    (feeMono : Monotone fee) (required : Finset α)
    (allRequired : ∀ X, accept X = true → required ⊆ X)
    (arcs : List α) (chosen : Finset α) (incumbent : Option (Finset α)) :
    pruneCutTreeWithRequired accept fee required chosen incumbent arcs =
      incumbent.merge (minOn fee) (pruneCutTree accept fee chosen arcs) := by
  induction arcs generalizing chosen incumbent with
  | nil =>
    by_cases bound : incumbentBounds fee (chosen ∪ required) incumbent = true
    · rw [pruneCutTreeWithRequired, ite_eq_left bound]
      apply (merge_incumbent_superset fee feeMono (chosen ∪ required) incumbent _ bound ?_).symm
      intro cut found
      obtain ⟨containsChosen, feasible⟩ :=
        pruneCutTree_result_spec accept fee acceptMono feeMono [] chosen cut found
      exact Finset.union_subset containsChosen (allRequired cut feasible)
    · rw [pruneCutTreeWithRequired, ite_eq_right bound, pruneCutTree]
      by_cases valid : accept chosen = true
      · have same : chosen ∪ required = chosen := Finset.union_eq_left.mpr (allRequired chosen valid)
        rw [same] at bound
        rw [ite_eq_left valid, ite_eq_left valid, merge_incumbent_chosen fee chosen incumbent bound]
      · rw [ite_eq_right valid, ite_eq_right valid]
        cases incumbent <;> rfl
  | cons a rest ih =>
    by_cases bound : incumbentBounds fee (chosen ∪ required) incumbent = true
    · rw [pruneCutTreeWithRequired, ite_eq_left bound]
      apply (merge_incumbent_superset fee feeMono (chosen ∪ required) incumbent _ bound ?_).symm
      intro cut found
      obtain ⟨containsChosen, feasible⟩ :=
        pruneCutTree_result_spec accept fee acceptMono feeMono (a :: rest) chosen cut found
      exact Finset.union_subset containsChosen (allRequired cut feasible)
    · rw [pruneCutTreeWithRequired, ite_eq_right bound, pruneCutTree]
      by_cases valid : accept chosen = true
      · have same : chosen ∪ required = chosen := Finset.union_eq_left.mpr (allRequired chosen valid)
        rw [same] at bound
        rw [ite_eq_left valid, ite_eq_left valid, merge_incumbent_chosen fee chosen incumbent bound]
      · rw [ite_eq_right valid, ite_eq_right valid]
        by_cases possible : accept (chosen ∪ (a :: rest).toFinset) = true
        · rw [ite_eq_left possible, ite_eq_left possible, ih, ih, merge_minOn_assoc]
        · rw [ite_eq_right possible, ite_eq_right possible]
          cases incumbent <;> rfl

private theorem pruneCutTreeWithIncumbent_eq_merge {α : Type*} [DecidableEq α]
    (accept : Finset α → Bool) (fee : Finset α → ℚ≥0)
    (acceptMono : ∀ ⦃X Y : Finset α⦄, X ⊆ Y → accept X = true → accept Y = true)
    (feeMono : Monotone fee) (arcs : List α) (chosen : Finset α) (incumbent : Option (Finset α)) :
    pruneCutTreeWithIncumbent accept fee chosen incumbent arcs =
      incumbent.merge (minOn fee) (pruneCutTree accept fee chosen arcs) := by
  exact pruneCutTreeWithRequired_eq_merge accept fee acceptMono feeMono ∅
    (fun _ _ => Finset.empty_subset _) arcs chosen incumbent

/-- A visit is one reached node of the ordered candidate tree. A closure
check is an invocation of the feasibility predicate. -/
structure CutSearchWork (α : Type*) where
  result : Option (Finset α)
  visits : Nat
  closureChecks : Nat

/-- Record the reached search tree and feasibility calls with the same
incumbent tests as the compiled search. -/
def incumbentCutWork {α : Type*} [DecidableEq α] (accept : Finset α → Bool)
    (fee : Finset α → ℚ≥0) (chosen : Finset α) (incumbent : Option (Finset α)) :
    List α → CutSearchWork α
  | [] =>
    if incumbentBounds fee chosen incumbent then ⟨incumbent,1,0⟩
    else if accept chosen then ⟨some chosen,1,1⟩ else ⟨incumbent,1,1⟩
  | a :: rest =>
    if incumbentBounds fee chosen incumbent then ⟨incumbent,1,0⟩
    else if accept chosen then ⟨some chosen,1,1⟩
    else if accept (chosen ∪ (a :: rest).toFinset) then
      let earlier := incumbentCutWork accept fee chosen incumbent rest
      let later := incumbentCutWork accept fee (insert a chosen) earlier.result rest
      ⟨later.result,1+earlier.visits+later.visits,2+earlier.closureChecks+later.closureChecks⟩
    else ⟨incumbent,1,2⟩

theorem incumbentCutWork_result {α : Type*} [DecidableEq α] (accept : Finset α → Bool)
    (fee : Finset α → ℚ≥0) (arcs : List α) (chosen : Finset α) (incumbent : Option (Finset α)) :
    (incumbentCutWork accept fee chosen incumbent arcs).result =
      pruneCutTreeWithIncumbent accept fee chosen incumbent arcs := by
  induction arcs generalizing chosen incumbent with
  | nil => simp only [incumbentCutWork,pruneCutTreeWithIncumbent,pruneCutTreeWithRequired,Finset.union_empty]; split <;> (try split) <;> rfl
  | cons a rest ih =>
    simp only [incumbentCutWork,pruneCutTreeWithIncumbent,pruneCutTreeWithRequired,Finset.union_empty]
    split
    · rfl
    · split
      · rfl
      · split
        · rw [ih, ih]
          rfl
        · rfl

/-- An explicit worst-case envelope on the recorded search structure.
The cost of each feasibility test and rational operation is separate. -/
theorem incumbentCutWork_bounds {α : Type*} [DecidableEq α] (accept : Finset α → Bool)
    (fee : Finset α → ℚ≥0) (arcs : List α) (chosen : Finset α) (incumbent : Option (Finset α)) :
    let run := incumbentCutWork accept fee chosen incumbent arcs
    run.visits + 1 ≤ 2^(arcs.length + 1) ∧ run.closureChecks ≤ 2*run.visits := by
  induction arcs generalizing chosen incumbent with
  | nil =>
    simp only [incumbentCutWork,List.length_nil,Nat.zero_add,pow_one]
    split <;> (try split) <;> (dsimp only; omega)
  | cons a rest ih =>
    have power : 2 ≤ 2^(rest.length+1) := by
      rw [pow_succ]
      have p : 0 < (2:Nat)^rest.length := Nat.pow_pos (by decide)
      omega
    simp only [incumbentCutWork,List.length_cons,Nat.add_assoc,pow_succ _ (rest.length+1)]
    split
    · change 1+1 ≤ 2^(rest.length+1)*2 ∧ 0 ≤ 2*1
      omega
    · split
      · change 1+1 ≤ 2^(rest.length+1)*2 ∧ 1 ≤ 2*1
        omega
      · split
        · let earlier := incumbentCutWork accept fee chosen incumbent rest
          let later := incumbentCutWork accept fee (insert a chosen) earlier.result rest
          have left := ih chosen incumbent
          have right := ih (insert a chosen) earlier.result
          change 1+(earlier.visits+later.visits)+1 ≤ 2^(rest.length+1)*2 ∧
            2+(earlier.closureChecks+later.closureChecks) ≤ 2*(1+(earlier.visits+later.visits))
          change earlier.visits+1 ≤ 2^(rest.length+1) ∧ earlier.closureChecks ≤ 2*earlier.visits at left
          change later.visits+1 ≤ 2^(rest.length+1) ∧ later.closureChecks ≤ 2*later.visits at right
          omega
        · change 1+1 ≤ 2^(rest.length+1)*2 ∧ 2 ≤ 2*1
          omega

private theorem incumbentCutWork_of_bound {α : Type*} [DecidableEq α] (accept : Finset α → Bool)
    (fee : Finset α → ℚ≥0) (chosen : Finset α) (incumbent : Option (Finset α)) (arcs : List α)
    (bound : incumbentBounds fee chosen incumbent = true) :
    incumbentCutWork accept fee chosen incumbent arcs = ⟨incumbent,1,0⟩ := by
  cases arcs <;> simp [incumbentCutWork,bound]

private theorem incumbentCutWork_required_last_of_prices {α : Type*} [DecidableEq α]
    (required : α) (optional : List α) (fee : Finset α → ℚ≥0)
    (price : ∀ a, fee {required} ≤ fee {a}) :
    incumbentCutWork (fun X => decide (required ∈ X)) fee ∅ none (optional ++ [required]) =
      ⟨some {required},2*optional.length+3,2*optional.length+4⟩ := by
  induction optional with
  | nil =>
    simp [incumbentCutWork,incumbentBounds]
  | cons a rest ih =>
    have keep : incumbentCutWork (fun X => decide (required ∈ X)) fee
        (insert a ∅) (some {required}) (rest ++ [required]) =
        ⟨some {required},1,0⟩ := by
      apply incumbentCutWork_of_bound
      simpa [incumbentBounds] using price a
    rw [List.cons_append,incumbentCutWork]
    have reaches : decide (required ∈ ∅ ∪ (a :: (rest ++ [required])).toFinset) = true := by
      simp
    have initial : incumbentBounds fee ∅ none = false := rfl
    have empty : decide (required ∈ (∅ : Finset α)) = false := by simp
    simp only [initial, Bool.false_eq_true, ite_false, empty, reaches, ite_true, ih]
    rw [keep]
    simp only [List.length_cons]
    congr 1 <;> omega


/-- When one arc is the only required arc and all arc prices are one,
the first-ordered required arc gives a linear visited-node bound even
with arbitrarily many later irrelevant arcs. -/
theorem incumbentCutWork_required_last {α : Type*} [DecidableEq α] (required : α)
    (optional : List α) :
    incumbentCutWork (fun X => decide (required ∈ X)) (fun X => (X.card : ℚ≥0))
      ∅ none (optional ++ [required]) =
      ⟨some {required},2*optional.length+3,2*optional.length+4⟩ := by
  apply incumbentCutWork_required_last_of_prices
  intro a
  simp

theorem selectAvoiding_eq_incumbent_tree {n : Nat} (A : Adjacency n) (D : List (Edge n))
    (avoid : Finset (Edge n)) (c : Edge n → ℚ≥0) :
    selectAvoiding A D avoid c =
      pruneCutTreeWithIncumbent (checkClosedDemands A D) (fun X => ∑ e ∈ X, c e)
        ∅ none (allowedArcs A avoid).reverse := by
  rw [pruneCutTreeWithIncumbent_eq_merge
    (acceptMono := fun _ _ sub valid => checkClosedDemands_mono A D sub valid)
    (feeMono := fun _ _ sub => Finset.sum_le_sum_of_subset sub)]
  simpa only [Option.merge_none_left] using selectAvoiding_eq_pruned_tree A D avoid c

/-- A realized direct demand arc must be removed by any feasible cut. -/
def directDemandArcs {n : Nat} (A : Adjacency n) (D : List (Edge n)) : Finset (Edge n) :=
  (D.filter (fun e => A[e.1.val][e.2.val])).toFinset

theorem directDemandArcs_subset_of_closed {n : Nat} (A : Adjacency n) (D : List (Edge n))
    (X : Finset (Edge n)) (feasible : checkClosedDemands A D X = true) :
    directDemandArcs A D ⊆ X := by
  rintro ⟨s,t⟩ member
  obtain ⟨listed, adjacency⟩ := List.mem_filter.mp (List.mem_toFinset.mp member)
  have cuts := (checkClosedDemands_iff A D X).mp feasible s t listed
  have distinct : s ≠ t := by
    intro same
    subst t
    exact not_edgeCutsPair_self _ _ _ cuts
  have actual : (graph A).Adj s t := adjacency
  let direct : SimplePath (graph A) s t := SimplePath.edge actual distinct
  obtain ⟨e, inPath, inCut⟩ := cuts direct
  have singleton : direct.edges = {(s,t)} := SimplePath.edge_edges actual distinct
  rw [singleton] at inPath
  have eq := Finset.mem_singleton.mp inPath
  exact eq ▸ inCut

theorem selectAvoiding_eq_required_tree {n : Nat} (A : Adjacency n) (D : List (Edge n))
    (avoid : Finset (Edge n)) (c : Edge n → ℚ≥0) :
    selectAvoiding A D avoid c =
      pruneCutTreeWithRequired (checkClosedDemands A D) (fun X => ∑ e ∈ X, c e)
        (directDemandArcs A D) ∅ none (allowedArcs A avoid).reverse := by
  rw [pruneCutTreeWithRequired_eq_merge
    (acceptMono := fun _ _ sub valid => checkClosedDemands_mono A D sub valid)
    (feeMono := fun _ _ sub => Finset.sum_le_sum_of_subset sub)
    (allRequired := directDemandArcs_subset_of_closed A D)]
  simpa only [Option.merge_none_left] using selectAvoiding_eq_pruned_tree A D avoid c

/-- Record the source-ordered incumbent search with the chosen-arc
price bound. Dispatch and the stronger direct-demand bound are separate. -/
def incumbentSearchWork {n : Nat} (A : Adjacency n) (D : List (Edge n))
    (avoid : Finset (Edge n)) (c : Edge n → ℚ≥0) : CutSearchWork (Edge n) :=
  incumbentCutWork (checkClosedDemands A D) (fun X => ∑ e ∈ X, c e) ∅ none (allowedArcs A avoid).reverse

theorem incumbentSearchWork_result {n : Nat} (A : Adjacency n) (D : List (Edge n))
    (avoid : Finset (Edge n)) (c : Edge n → ℚ≥0) :
    (incumbentSearchWork A D avoid c).result = selectAvoiding A D avoid c := by
  unfold incumbentSearchWork
  rw [incumbentCutWork_result]
  exact (selectAvoiding_eq_incumbent_tree A D avoid c).symm

theorem incumbentSearchWork_bounds {n : Nat} (A : Adjacency n) (D : List (Edge n))
    (avoid : Finset (Edge n)) (c : Edge n → ℚ≥0) :
    let run := incumbentSearchWork A D avoid c
    run.visits + 1 ≤ 2^((allowedArcs A avoid).length + 1) ∧ run.closureChecks ≤ 2*run.visits := by
  simpa only [incumbentSearchWork,List.length_reverse] using
    incumbentCutWork_bounds (checkClosedDemands A D) (fun X => ∑ e ∈ X, c e)
      (allowedArcs A avoid).reverse ∅ none

/-- The recorded required-arc search uses the price of the union
with the certified required set as its branch lower bound. -/
def requiredCutWork {α : Type*} [DecidableEq α] (accept : Finset α → Bool)
    (fee : Finset α → ℚ≥0) (required chosen : Finset α) (incumbent : Option (Finset α))
    (arcs : List α) : CutSearchWork α :=
  incumbentCutWork accept (fun X => fee (X ∪ required)) chosen incumbent arcs

private theorem incumbentCutWork_feasible {α : Type*} [DecidableEq α] (accept : Finset α → Bool)
    (fee : Finset α → ℚ≥0) (arcs : List α) (chosen : Finset α) (incumbent : Option (Finset α))
    (valid : incumbent.all accept = true) :
    (incumbentCutWork accept fee chosen incumbent arcs).result.all accept = true := by
  induction arcs generalizing chosen incumbent with
  | nil =>
    simp only [incumbentCutWork]
    split
    · exact valid
    · split <;> assumption
  | cons a rest ih =>
    simp only [incumbentCutWork]
    split
    · exact valid
    · split
      · assumption
      · split
        · exact ih _ _ (ih _ _ valid)
        · exact valid

theorem requiredCutWork_result {α : Type*} [DecidableEq α] (accept : Finset α → Bool)
    (fee : Finset α → ℚ≥0) (required : Finset α)
    (allRequired : ∀ X, accept X = true → required ⊆ X)
    (arcs : List α) (chosen : Finset α) (incumbent : Option (Finset α)) (valid : incumbent.all accept = true) :
    (requiredCutWork accept fee required chosen incumbent arcs).result =
      pruneCutTreeWithRequired accept fee required chosen incumbent arcs := by
  let adjusted (X : Finset α) := fee (X ∪ required)
  have bounds (given : Finset α) (prior : Option (Finset α)) (good : prior.all accept = true) :
      incumbentBounds adjusted given prior = incumbentBounds fee (given ∪ required) prior := by
    cases prior with
    | none => rfl
    | some cut =>
      have exactCut : cut ∪ required = cut := Finset.union_eq_left.mpr (allRequired cut good)
      simp [incumbentBounds,adjusted,exactCut]
  unfold requiredCutWork
  change (incumbentCutWork accept adjusted chosen incumbent arcs).result = _
  induction arcs generalizing chosen incumbent with
  | nil =>
    simp only [incumbentCutWork,pruneCutTreeWithRequired,bounds chosen incumbent valid]
    split <;> (try split) <;> rfl
  | cons a rest ih =>
    simp only [incumbentCutWork,pruneCutTreeWithRequired,bounds chosen incumbent valid]
    split
    · rfl
    · split
      · rfl
      · split
        · have earlier := incumbentCutWork_feasible accept adjusted rest chosen incumbent valid
          rw [ih (insert a chosen) _ earlier, ih chosen incumbent valid]
        · rfl

/-- The same mandatory-earliest case has linear visit and call counts for
arbitrary monotone prices when the required price is included in the bound. -/
theorem requiredCutWork_required_last {α : Type*} [DecidableEq α] (required : α)
    (optional : List α) (fee : Finset α → ℚ≥0) (feeMono : Monotone fee) :
    requiredCutWork (fun X => decide (required ∈ X)) fee {required} ∅ none
      (optional ++ [required]) = ⟨some {required},2*optional.length+3,2*optional.length+4⟩ := by
  unfold requiredCutWork
  apply incumbentCutWork_required_last_of_prices
  intro a
  apply feeMono
  simp

/-- The count for the compiled direct-demand lower-bound search itself.
Dispatch and constructing the mandatory set are separate. -/
def requiredSearchWork {n : Nat} (A : Adjacency n) (D : List (Edge n))
    (avoid : Finset (Edge n)) (c : Edge n → ℚ≥0) : CutSearchWork (Edge n) :=
  requiredCutWork (checkClosedDemands A D) (fun X => ∑ e ∈ X, c e)
    (directDemandArcs A D) ∅ none (allowedArcs A avoid).reverse

theorem requiredSearchWork_result {n : Nat} (A : Adjacency n) (D : List (Edge n))
    (avoid : Finset (Edge n)) (c : Edge n → ℚ≥0) :
    (requiredSearchWork A D avoid c).result = selectAvoiding A D avoid c := by
  unfold requiredSearchWork
  rw [requiredCutWork_result (allRequired := directDemandArcs_subset_of_closed A D) (valid := rfl)]
  exact (selectAvoiding_eq_required_tree A D avoid c).symm

theorem requiredSearchWork_bounds {n : Nat} (A : Adjacency n) (D : List (Edge n))
    (avoid : Finset (Edge n)) (c : Edge n → ℚ≥0) :
    let run := requiredSearchWork A D avoid c
    run.visits + 1 ≤ 2^((allowedArcs A avoid).length + 1) ∧ run.closureChecks ≤ 2*run.visits := by
  simpa only [requiredSearchWork,requiredCutWork,List.length_reverse] using
    incumbentCutWork_bounds (checkClosedDemands A D)
      (fun X => ∑ e ∈ X ∪ directDemandArcs A D, c e) (allowedArcs A avoid).reverse ∅ none

/-- The two-edge routes with a common ordered endpoint pair and no arc
already in the fixed cut. Distinct internal vertices yield edge-disjoint
routes after excluding the endpoints. -/
def uncoveredTwoHopMiddles {n : Nat} (A : Adjacency n) (fixed : Finset (Edge n))
    (s t : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun u =>
    s ≠ u ∧ u ≠ t ∧ A[s.val][u.val] = true ∧ A[u.val][t.val] = true ∧
      (s,u) ∉ fixed ∧ (u,t) ∉ fixed

set_option maxHeartbeats 600000 in
/-- An admissible price lower bound for a branch with a fixed partial
cut and one listed demand. The disjoint untouched two-edge paths
contribute the minimum price of an arc in each path. -/
theorem twoHopDemandPriceLower {n : Nat} (A : Adjacency n)
    (s t : Fin n) (fixed X : Finset (Edge n)) (c : Edge n → ℚ≥0)
    (includes : fixed ⊆ X) (feasible : EdgeCutsPair (graph A) X s t) :
    (∑ e ∈ fixed, c e) +
      (∑ u ∈ uncoveredTwoHopMiddles A fixed s t, min (c (s,u)) (c (u,t))) ≤ ∑ e ∈ X, c e := by
  classical
  let mids := uncoveredTwoHopMiddles A fixed s t
  let witness (u : Fin n) : Edge n := if (s,u) ∈ X then (s,u) else (u,t)
  have inside (u : Fin n) (hu : u ∈ mids) : witness u ∈ X := by
    by_cases first : (s,u) ∈ X
    · simp [witness,first]
    · simp only [witness,first,ite_false]
      by_contra second
      obtain ⟨_,_,left,right,_,_⟩ := (Finset.mem_filter.mp hu).2
      let walk : DirectedWalk (edgeDeletedGraph (graph A) X) s t :=
        .cons ⟨left,first⟩ (.cons ⟨right,second⟩ (.refl t))
      exact (edgeCutsPair_iff_no_deleted_walk _ _ _ _).mp feasible ⟨walk⟩
  have outside (u : Fin n) (hu : u ∈ mids) : witness u ∉ fixed := by
    obtain ⟨_,_,_,_,left,right⟩ := (Finset.mem_filter.mp hu).2
    by_cases first : (s,u) ∈ X <;> simp [witness,first,left,right]
  have distinct (u : Fin n) (hu : u ∈ mids) (v : Fin n) (hv : v ∈ mids)
      (same : witness u = witness v) : u = v := by
    have uNotT := (Finset.mem_filter.mp hu).2.2.1
    have sNotU := (Finset.mem_filter.mp hu).2.1
    by_cases left : (s,u) ∈ X <;> by_cases right : (s,v) ∈ X
    · exact congrArg Prod.snd (by simpa [witness,left,right] using same : (s,u) = (s,v))
    · exact False.elim (uNotT (congrArg Prod.snd (by simpa [witness,left,right] using same : (s,u) = (v,t))))
    · exact False.elim (sNotU (congrArg Prod.fst (by simpa [witness,left,right] using same : (u,t) = (s,v))).symm)
    · exact congrArg Prod.fst (by simpa [witness,left,right] using same : (u,t) = (v,t))
  have selected : mids.image witness ⊆ X := by
    intro e member
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp member
    exact inside u hu
  have disjoint : Disjoint fixed (mids.image witness) := by
    apply Finset.disjoint_left.mpr
    intro e fixedMem selectedMem
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp selectedMem
    exact outside u hu fixedMem
  have pathPrices : (∑ u ∈ mids, min (c (s,u)) (c (u,t))) ≤ ∑ e ∈ mids.image witness, c e := by
    rw [Finset.sum_image distinct]
    apply Finset.sum_le_sum
    intro u _
    by_cases first : (s,u) ∈ X
    · simp [witness,first]
    · simp [witness,first]
  have total : (∑ e ∈ fixed, c e) + (∑ e ∈ mids.image witness, c e) ≤ ∑ e ∈ X, c e := by
    rw [← Finset.sum_union disjoint]
    exact Finset.sum_le_sum_of_subset (Finset.union_subset includes selected)
  exact (add_le_add le_rfl pathPrices).trans total

private def priceBoundKeepsIncumbent {α : Type*} (fee lower : Finset α → ℚ≥0)
    (chosen : Finset α) (incumbent : Option (Finset α)) : Bool :=
  incumbent.any (fun best => decide (fee best ≤ lower chosen))

private def pruneCutTreeWithPriceBound {α : Type*} [DecidableEq α] (accept : Finset α → Bool)
    (fee lower : Finset α → ℚ≥0) (chosen : Finset α) (incumbent : Option (Finset α)) :
    List α → Option (Finset α)
  | [] =>
    if priceBoundKeepsIncumbent fee lower chosen incumbent then incumbent
    else if accept chosen then incumbent.merge (minOn fee) (some chosen) else incumbent
  | a :: rest =>
    if priceBoundKeepsIncumbent fee lower chosen incumbent then incumbent
    else if accept chosen then incumbent.merge (minOn fee) (some chosen)
    else if accept (chosen ∪ (a :: rest).toFinset) then
      let earlier := pruneCutTreeWithPriceBound accept fee lower chosen incumbent rest
      pruneCutTreeWithPriceBound accept fee lower (insert a chosen) earlier rest
    else incumbent

private theorem merge_kept_by_priceBound {α : Type*} (fee lower : Finset α → ℚ≥0)
    (chosen : Finset α) (incumbent result : Option (Finset α))
    (bound : priceBoundKeepsIncumbent fee lower chosen incumbent = true)
    (lowerBound : ∀ cut, result = some cut → lower chosen ≤ fee cut) :
    incumbent.merge (minOn fee) result = incumbent := by
  cases incumbent with
  | none => simp [priceBoundKeepsIncumbent] at bound
  | some best =>
    cases result with
    | none => rfl
    | some cut =>
      have bestLe : fee best ≤ lower chosen := by simpa [priceBoundKeepsIncumbent] using bound
      simp [Option.merge, minOn_eq_left (bestLe.trans (lowerBound cut rfl))]

private theorem pruneCutTreeWithPriceBound_eq_merge {α : Type*} [DecidableEq α]
    (accept : Finset α → Bool) (fee lower : Finset α → ℚ≥0)
    (acceptMono : ∀ ⦃X Y : Finset α⦄, X ⊆ Y → accept X = true → accept Y = true)
    (feeMono : Monotone fee)
    (sound : ∀ ⦃chosen X⦄, chosen ⊆ X → accept X = true → lower chosen ≤ fee X)
    (arcs : List α) (chosen : Finset α) (incumbent : Option (Finset α)) :
    pruneCutTreeWithPriceBound accept fee lower chosen incumbent arcs =
      incumbent.merge (minOn fee) (pruneCutTree accept fee chosen arcs) := by
  have prune (todo : List α) (fixed : Finset α) (best : Option (Finset α))
      (bound : priceBoundKeepsIncumbent fee lower fixed best = true) :
      best.merge (minOn fee) (pruneCutTree accept fee fixed todo) = best := by
    apply merge_kept_by_priceBound fee lower fixed best _ bound
    intro cut found
    obtain ⟨includes, feasible⟩ := pruneCutTree_result_spec accept fee acceptMono feeMono todo fixed cut found
    exact sound includes feasible
  induction arcs generalizing chosen incumbent with
  | nil =>
    rw [pruneCutTreeWithPriceBound]
    by_cases bound : priceBoundKeepsIncumbent fee lower chosen incumbent = true
    · rw [ite_eq_left bound, prune [] chosen incumbent bound]
    · rw [ite_eq_right bound, pruneCutTree]
      by_cases valid : accept chosen = true
      · rw [ite_eq_left valid, ite_eq_left valid]
      · rw [ite_eq_right valid, ite_eq_right valid, Option.merge_none_right]
  | cons a rest ih =>
    rw [pruneCutTreeWithPriceBound]
    by_cases bound : priceBoundKeepsIncumbent fee lower chosen incumbent = true
    · rw [ite_eq_left bound, prune (a :: rest) chosen incumbent bound]
    · rw [ite_eq_right bound, pruneCutTree]
      by_cases valid : accept chosen = true
      · rw [ite_eq_left valid, ite_eq_left valid]
      · rw [ite_eq_right valid, ite_eq_right valid]
        by_cases possible : accept (chosen ∪ (a :: rest).toFinset) = true
        · rw [ite_eq_left possible, ite_eq_left possible, ih, ih, merge_minOn_assoc]
        · rw [ite_eq_right possible, ite_eq_right possible, Option.merge_none_right]

/-- Price lower bound using the required direct arcs and the uncovered
two-edge routes for the first listed demand. -/
def firstDemandPriceBound {n : Nat} (A : Adjacency n) (D : List (Edge n))
    (required : Finset (Edge n)) (c : Edge n → ℚ≥0) (chosen : Finset (Edge n)) : ℚ≥0 :=
  let fixed := chosen ∪ required
  let remainder := match D with
    | [] => 0
    | (s,t) :: _ => ∑ u ∈ uncoveredTwoHopMiddles A fixed s t, min (c (s,u)) (c (u,t))
  (∑ e ∈ fixed, c e) + remainder

theorem firstDemandPriceBound_le {n : Nat} (A : Adjacency n) (D : List (Edge n))
    (c : Edge n → ℚ≥0) {chosen X : Finset (Edge n)}
    (includes : chosen ⊆ X) (accepts : checkClosedDemands A D X = true) :
    firstDemandPriceBound A D (directDemandArcs A D) c chosen ≤ ∑ e ∈ X, c e := by
  have fixed : chosen ∪ directDemandArcs A D ⊆ X :=
    Finset.union_subset includes (directDemandArcs_subset_of_closed A D X accepts)
  cases D with
  | nil =>
    simpa [firstDemandPriceBound] using Finset.sum_le_sum_of_subset (f := c) fixed
  | cons first rest =>
    obtain ⟨s,t⟩ := first
    have cut := (checkClosedDemands_iff A ((s,t) :: rest) X).mp accepts s t (by simp)
    exact twoHopDemandPriceLower A s t (chosen ∪ directDemandArcs A ((s,t) :: rest)) X c fixed cut

theorem selectAvoiding_eq_twoHop_tree {n : Nat} (A : Adjacency n) (D : List (Edge n))
    (avoid : Finset (Edge n)) (c : Edge n → ℚ≥0) :
    selectAvoiding A D avoid c =
      pruneCutTreeWithPriceBound (checkClosedDemands A D) (fun X => ∑ e ∈ X, c e)
        (firstDemandPriceBound A D (directDemandArcs A D) c) ∅ none (allowedArcs A avoid).reverse := by
  rw [pruneCutTreeWithPriceBound_eq_merge
    (acceptMono := fun _ _ sub valid => checkClosedDemands_mono A D sub valid)
    (feeMono := fun _ _ sub => Finset.sum_le_sum_of_subset sub)
    (sound := fun _ _ sub valid => firstDemandPriceBound_le A D c sub valid)]
  simpa only [Option.merge_none_left] using selectAvoiding_eq_pruned_tree A D avoid c

/-- These counters cover visits, feasibility calls and applications of
the lower-bound function. They do not charge the cost inside a call. -/
structure PriceBoundSearchWork (α : Type*) extends CutSearchWork α where
  priceChecks : Nat

def priceBoundCutWork {α : Type*} [DecidableEq α]
    (accept : Finset α → Bool) (fee lower : Finset α → ℚ≥0)
    (chosen : Finset α) (incumbent : Option (Finset α)) :
    List α → PriceBoundSearchWork α
  | [] =>
    let checked := incumbent.isSome.toNat
    if priceBoundKeepsIncumbent fee lower chosen incumbent then ⟨⟨incumbent,1,0⟩,checked⟩
    else if accept chosen then ⟨⟨incumbent.merge (minOn fee) (some chosen),1,1⟩,checked⟩
    else ⟨⟨incumbent,1,1⟩,checked⟩
  | a :: rest =>
    let checked := incumbent.isSome.toNat
    if priceBoundKeepsIncumbent fee lower chosen incumbent then ⟨⟨incumbent,1,0⟩,checked⟩
    else if accept chosen then ⟨⟨incumbent.merge (minOn fee) (some chosen),1,1⟩,checked⟩
    else if accept (chosen ∪ (a :: rest).toFinset) then
      let earlier := priceBoundCutWork accept fee lower chosen incumbent rest
      let later := priceBoundCutWork accept fee lower (insert a chosen) earlier.result rest
      ⟨⟨later.result,1+earlier.visits+later.visits,2+earlier.closureChecks+later.closureChecks⟩,
        checked+earlier.priceChecks+later.priceChecks⟩
    else ⟨⟨incumbent,1,2⟩,checked⟩

private theorem priceBoundCutWork_result {α : Type*} [DecidableEq α]
    (accept : Finset α → Bool) (fee lower : Finset α → ℚ≥0)
    (arcs : List α) (chosen : Finset α) (incumbent : Option (Finset α)) :
    (priceBoundCutWork accept fee lower chosen incumbent arcs).result =
      pruneCutTreeWithPriceBound accept fee lower chosen incumbent arcs := by
  induction arcs generalizing chosen incumbent with
  | nil =>
    simp only [priceBoundCutWork,pruneCutTreeWithPriceBound]
    split <;> (try split) <;> rfl
  | cons a rest ih =>
    simp only [priceBoundCutWork,pruneCutTreeWithPriceBound]
    split
    · rfl
    · split
      · rfl
      · split
        · rw [ih, ih]
        · rfl

private theorem priceBoundCutWork_bounds {α : Type*} [DecidableEq α]
    (accept : Finset α → Bool) (fee lower : Finset α → ℚ≥0)
    (arcs : List α) (chosen : Finset α) (incumbent : Option (Finset α)) :
    let run := priceBoundCutWork accept fee lower chosen incumbent arcs
    run.visits + 1 ≤ 2^(arcs.length + 1) ∧ run.closureChecks ≤ 2*run.visits ∧
      run.priceChecks ≤ run.visits := by
  have guard (best : Option (Finset α)) : best.isSome.toNat ≤ 1 := by cases best <;> simp
  induction arcs generalizing chosen incumbent with
  | nil =>
    have checked := guard incumbent
    simp only [priceBoundCutWork,List.length_nil,Nat.zero_add,pow_one]
    split <;> (try split) <;> (dsimp only; omega)
  | cons a rest ih =>
    have checked := guard incumbent
    have power : 2 ≤ 2^(rest.length+1) := by
      rw [pow_succ]
      have p : 0 < (2:Nat)^rest.length := Nat.pow_pos (by decide)
      omega
    simp only [priceBoundCutWork,List.length_cons,Nat.add_assoc,pow_succ _ (rest.length+1)]
    split
    · change 1+1 ≤ 2^(rest.length+1)*2 ∧ 0 ≤ 2*1 ∧ incumbent.isSome.toNat ≤ 1
      omega
    · split
      · change 1+1 ≤ 2^(rest.length+1)*2 ∧ 1 ≤ 2*1 ∧ incumbent.isSome.toNat ≤ 1
        omega
      · split
        · let earlier := priceBoundCutWork accept fee lower chosen incumbent rest
          let later := priceBoundCutWork accept fee lower (insert a chosen) earlier.result rest
          have left := ih chosen incumbent
          have right := ih (insert a chosen) earlier.result
          change 1+(earlier.visits+later.visits)+1 ≤ 2^(rest.length+1)*2 ∧
            2+(earlier.closureChecks+later.closureChecks) ≤ 2*(1+(earlier.visits+later.visits)) ∧
            incumbent.isSome.toNat+(earlier.priceChecks+later.priceChecks) ≤ 1+(earlier.visits+later.visits)
          change earlier.visits+1 ≤ 2^(rest.length+1) ∧ earlier.closureChecks ≤ 2*earlier.visits ∧
            earlier.priceChecks ≤ earlier.visits at left
          change later.visits+1 ≤ 2^(rest.length+1) ∧ later.closureChecks ≤ 2*later.visits ∧
            later.priceChecks ≤ later.visits at right
          omega
        · change 1+1 ≤ 2^(rest.length+1)*2 ∧ 2 ≤ 2*1 ∧ incumbent.isSome.toNat ≤ 1
          omega

/-- When either of two arcs suffices and the earlier one's price already
is at most every branch lower bound, the ordered search visits
exactly two additional nodes per optional arc. The lower-bound premise
ensures an incumbent at that price prunes every later sibling. -/
theorem priceBoundCutWork_two_alternatives {α : Type*} [DecidableEq α]
    (first second : α) (optional : List α) (fee lower : Finset α → ℚ≥0)
    (guard : ∀ X, fee {first} ≤ lower X) :
    priceBoundCutWork (fun X => decide (first ∈ X ∨ second ∈ X)) fee lower ∅ none
      (optional ++ [second,first]) =
      ⟨⟨some {first},2*optional.length+5,2*optional.length+6⟩,optional.length+1⟩ := by
  let accept : Finset α → Bool := fun X => decide (first ∈ X ∨ second ∈ X)
  have skip (chosen : Finset α) (todo : List α) :
      priceBoundCutWork accept fee lower chosen (some {first}) todo = ⟨⟨some {first},1,0⟩,1⟩ := by
    cases todo <;> simp [priceBoundCutWork,priceBoundKeepsIncumbent,guard]
  have acceptEmpty : accept ∅ = false := by simp [accept]
  have acceptFirst : accept {first} = true := by simp [accept]
  have maxAccept (pre : List α) : accept (pre ++ [first]).toFinset = true := by simp [accept]
  have last :
      priceBoundCutWork accept fee lower ∅ none [first] = ⟨⟨some {first},3,4⟩,0⟩ := by
    simp [priceBoundCutWork,priceBoundKeepsIncumbent,acceptEmpty,acceptFirst]
  change priceBoundCutWork accept fee lower ∅ none (optional ++ [second,first]) = _
  induction optional with
  | nil =>
    have max := maxAccept [second]
    simp only [List.nil_append,List.length_nil,Nat.mul_zero,Nat.zero_add]
    rw [priceBoundCutWork]
    simp only [priceBoundKeepsIncumbent,Option.any_none, Bool.false_eq_true, ite_false,
      acceptEmpty,Finset.empty_union]
    change (if accept ([second] ++ [first]).toFinset then _ else _) = _
    rw [ite_eq_left (show accept ([second] ++ [first]).toFinset = true from max)]
    simp [last,skip]
  | cons a rest ih =>
    simp only [List.cons_append,List.length_cons] at *
    rw [priceBoundCutWork]
    simp only [priceBoundKeepsIncumbent,Option.any_none, Bool.false_eq_true, ite_false,
      acceptEmpty,Finset.empty_union]
    have yes : accept (a :: (rest ++ [second,first])).toFinset = true := by simp [accept]
    rw [ite_eq_left yes]
    simp only [ih,skip,Option.isSome_none,Bool.toNat_false]
    congr 2 <;> omega

/-- Count the two-hop tree on every allowed arc. Empty-cut and free-cut dispatch,
the mandatory-set computation and the costs inside a test are separate. -/
def twoHopSearchWork {n : Nat} (A : Adjacency n) (D : List (Edge n))
    (avoid : Finset (Edge n)) (c : Edge n → ℚ≥0) : PriceBoundSearchWork (Edge n) :=
  priceBoundCutWork (checkClosedDemands A D) (fun X => ∑ e ∈ X, c e)
    (firstDemandPriceBound A D (directDemandArcs A D) c) ∅ none (allowedArcs A avoid).reverse

theorem twoHopSearchWork_result {n : Nat} (A : Adjacency n) (D : List (Edge n))
    (avoid : Finset (Edge n)) (c : Edge n → ℚ≥0) :
    (twoHopSearchWork A D avoid c).result = selectAvoiding A D avoid c := by
  unfold twoHopSearchWork
  rw [priceBoundCutWork_result]
  exact (selectAvoiding_eq_twoHop_tree A D avoid c).symm

theorem twoHopSearchWork_bounds {n : Nat} (A : Adjacency n) (D : List (Edge n))
    (avoid : Finset (Edge n)) (c : Edge n → ℚ≥0) :
    let run := twoHopSearchWork A D avoid c
    run.visits + 1 ≤ 2^((allowedArcs A avoid).length + 1) ∧ run.closureChecks ≤ 2*run.visits ∧
      run.priceChecks ≤ run.visits := by
  simpa only [twoHopSearchWork,List.length_reverse] using
    priceBoundCutWork_bounds (checkClosedDemands A D) (fun X => ∑ e ∈ X, c e)
      (firstDemandPriceBound A D (directDemandArcs A D) c) (allowedArcs A avoid).reverse ∅ none

private theorem pruneCutTree_split {α : Type*} [DecidableEq α]
    (accept : Finset α → Bool) (fee : Finset α → ℚ≥0)
    (acceptMono : ∀ ⦃X Y : Finset α⦄, X ⊆ Y → accept X = true → accept Y = true)
    (feeMono : Monotone fee) (a : α) (rest : List α) (chosen : Finset α) :
    pruneCutTree accept fee chosen (a :: rest) =
      (pruneCutTree accept fee chosen rest).merge (minOn fee)
        (pruneCutTree accept fee (insert a chosen) rest) := by
  rw [pruneCutTree_eq_minOn accept fee acceptMono feeMono (a :: rest) chosen,
    pruneCutTree_eq_minOn accept fee acceptMono feeMono rest chosen,
    pruneCutTree_eq_minOn accept fee acceptMono feeMono rest (insert a chosen)]
  have appendLast (ys : List α) : chosen ∪ (ys ++ [a]).toFinset = insert a chosen ∪ ys.toFinset := by
    ext e
    simp [List.toFinset_append]
  rw [List.reverse_cons,List.sublists_concat,List.map_append,List.filter_append,List.minOn?_append]
  simp only [List.map_map,Function.comp_def,appendLast]

private theorem minOn_merge_insert {α : Type*} [DecidableEq α]
    (fee : Finset α → ℚ≥0) (feeMono : Monotone fee) (a : α) (xs : List (Finset α)) :
    (xs.minOn? fee).merge (minOn fee) ((xs.map (insert a)).minOn? fee) = xs.minOn? fee := by
  cases left : xs.minOn? fee with
  | none =>
    have empty : xs = [] := by
      by_contra nonempty
      have someLeft : (xs.minOn? fee).isSome := List.isSome_minOn?_iff.mpr nonempty
      simp [left] at someLeft
    simp [empty]
  | some first =>
    cases right : (xs.map (insert a)).minOn? fee with
    | none => rfl
    | some later =>
      obtain ⟨preimage,onLeft,eq⟩ := List.mem_map.mp (List.minOn?_mem right)
      have minimal : fee first ≤ fee preimage := by
        rw [← List.minOn_eq_of_minOn?_eq_some left]
        exact List.apply_minOn_le_of_mem (f := fee) onLeft
      have order : fee first ≤ fee later := minimal.trans (eq ▸ feeMono (Finset.subset_insert a preimage))
      simp [Option.merge,minOn_eq_left order]

private theorem pruneCutTree_skip_invariant {α : Type*} [DecidableEq α]
    (accept : Finset α → Bool) (fee : Finset α → ℚ≥0)
    (acceptMono : ∀ ⦃X Y : Finset α⦄, X ⊆ Y → accept X = true → accept Y = true)
    (feeMono : Monotone fee) (a : α) (unchanged : ∀ X, accept (insert a X) = accept X)
    (rest : List α) (chosen : Finset α) :
    pruneCutTree accept fee chosen (a :: rest) = pruneCutTree accept fee chosen rest := by
  rw [pruneCutTree_split accept fee acceptMono feeMono]
  rw [pruneCutTree_eq_minOn accept fee acceptMono feeMono rest chosen,
    pruneCutTree_eq_minOn accept fee acceptMono feeMono rest (insert a chosen)]
  let xs := rest.reverse.sublists.map fun ys => chosen ∪ ys.toFinset
  have mapInsert :
      rest.reverse.sublists.map (fun ys => insert a chosen ∪ ys.toFinset) = xs.map (insert a) := by
    simp only [xs,List.map_map,Function.comp_def,Finset.insert_union]
  have filterInsert : (xs.map (insert a)).filter accept = (xs.filter accept).map (insert a) := by
    rw [List.filter_map]
    have same : accept ∘ insert a = accept := funext unchanged
    rw [same]
  rw [mapInsert,filterInsert]
  exact minOn_merge_insert fee feeMono a (xs.filter accept)

private theorem pruneCutTree_filter_invariant {α : Type*} [DecidableEq α]
    (accept : Finset α → Bool) (fee : Finset α → ℚ≥0)
    (acceptMono : ∀ ⦃X Y : Finset α⦄, X ⊆ Y → accept X = true → accept Y = true)
    (feeMono : Monotone fee) (keep : α → Bool)
    (unchanged : ∀ a, keep a = false → ∀ X, accept (insert a X) = accept X)
    (arcs : List α) (chosen : Finset α) :
    pruneCutTree accept fee chosen (arcs.filter keep) = pruneCutTree accept fee chosen arcs := by
  induction arcs generalizing chosen with
  | nil => rfl
  | cons a rest ih =>
    cases kept : keep a with
    | false =>
      rw [List.filter_cons_of_neg (by simp [kept]), ih,
        pruneCutTree_skip_invariant accept fee acceptMono feeMono a (unchanged a kept)]
    | true =>
      rw [List.filter_cons_of_pos kept, pruneCutTree_split accept fee acceptMono feeMono,
        pruneCutTree_split accept fee acceptMono feeMono, ih, ih]

private theorem checkClosedDemands_insert_outside_corridor {n : Nat}
    (A : Adjacency n) (D : List (Edge n)) (a : Edge n)
    (outside : a ∉ RationalDemandPathCorridor.corridor A D) (X : Finset (Edge n)) :
    checkClosedDemands A D (insert a X) = checkClosedDemands A D X := by
  apply Bool.eq_iff_iff.mpr
  rw [checkClosedDemands_iff,checkClosedDemands_iff]
  constructor
  · intro valid s t listed p
    obtain ⟨e,onPath,hit⟩ := valid s t listed p
    refine ⟨e,onPath,?_⟩
    rcases Finset.mem_insert.mp hit with rfl | inside
    · exact (outside (RationalDemandPathCorridor.corridor_covers A D listed p onPath)).elim
    · exact inside
  · intro valid s t listed
    exact edgeCutsPair_mono (Finset.subset_insert a X) (valid s t listed)

/-- Candidate arcs in their original order, restricted to the demand
corridor and excluding avoided arcs. -/
def allowedCorridorArcs {n : Nat} (A : Adjacency n) (D : List (Edge n))
    (avoid : Finset (Edge n)) : List (Edge n) :=
  let covered := RationalDemandPathCorridor.corridor A D
  (allowedArcs A avoid).filter fun e => decide (e ∈ covered)

/-- The corridor removes only arcs irrelevant to feasibility. With
nonnegative prices, the earlier candidate without such an arc wins
every tie with its extension. -/
theorem selectAvoiding_eq_corridor_tree {n : Nat} (A : Adjacency n) (D : List (Edge n))
    (avoid : Finset (Edge n)) (c : Edge n → ℚ≥0) :
    selectAvoiding A D avoid c =
      pruneCutTreeWithPriceBound (checkClosedDemands A D) (fun X => ∑ e ∈ X, c e)
        (firstDemandPriceBound A D (directDemandArcs A D) c) ∅ none
        (allowedCorridorArcs A D avoid).reverse := by
  rw [pruneCutTreeWithPriceBound_eq_merge
    (acceptMono := fun _ _ sub valid => checkClosedDemands_mono A D sub valid)
    (feeMono := fun _ _ sub => Finset.sum_le_sum_of_subset sub)
    (sound := fun _ _ sub valid => firstDemandPriceBound_le A D c sub valid)]
  simp only [Option.merge_none_left,allowedCorridorArcs,← List.filter_reverse]
  rw [pruneCutTree_filter_invariant (acceptMono := fun _ _ sub valid => checkClosedDemands_mono A D sub valid)
    (feeMono := fun _ _ sub => Finset.sum_le_sum_of_subset sub)
    (unchanged := fun a absent X =>
      checkClosedDemands_insert_outside_corridor A D a (by simpa using absent) X)]
  exact selectAvoiding_eq_pruned_tree A D avoid c

/-- Count the same corridor-restricted two-hop fallback used by the
compiled selector. Dispatch and the corridor calculation are separate. -/
def corridorSearchWork {n : Nat} (A : Adjacency n) (D : List (Edge n))
    (avoid : Finset (Edge n)) (c : Edge n → ℚ≥0) : PriceBoundSearchWork (Edge n) :=
  priceBoundCutWork (checkClosedDemands A D) (fun X => ∑ e ∈ X, c e)
    (firstDemandPriceBound A D (directDemandArcs A D) c) ∅ none (allowedCorridorArcs A D avoid).reverse

theorem corridorSearchWork_result {n : Nat} (A : Adjacency n) (D : List (Edge n))
    (avoid : Finset (Edge n)) (c : Edge n → ℚ≥0) :
    (corridorSearchWork A D avoid c).result = selectAvoiding A D avoid c := by
  unfold corridorSearchWork
  rw [priceBoundCutWork_result]
  exact (selectAvoiding_eq_corridor_tree A D avoid c).symm

theorem corridorSearchWork_bounds {n : Nat} (A : Adjacency n) (D : List (Edge n))
    (avoid : Finset (Edge n)) (c : Edge n → ℚ≥0) :
    let run := corridorSearchWork A D avoid c
    run.visits + 1 ≤ 2^((allowedCorridorArcs A D avoid).length + 1) ∧
      run.closureChecks ≤ 2*run.visits ∧ run.priceChecks ≤ run.visits := by
  simpa only [corridorSearchWork,List.length_reverse] using
    priceBoundCutWork_bounds (checkClosedDemands A D) (fun X => ∑ e ∈ X, c e)
      (firstDemandPriceBound A D (directDemandArcs A D) c) (allowedCorridorArcs A D avoid).reverse ∅ none

private def selectAvoidingEarly {n : ℕ} (A : Adjacency n) (D : List (Edge n))
    (avoid : Finset (Edge n)) (c : Edge n → ℚ≥0) : Option (Finset (Edge n)) :=
  if checkCutClosure A D ∅ then some ∅
  else
    let free := zeroPriceArcs A avoid c
    if checkClosedDemands A D free.toFinset then
      some (greedyFirstCut (checkClosedDemands A D) ∅ free.reverse)
    else pruneCutTreeWithPriceBound (checkClosedDemands A D) (fun X => ∑ e ∈ X, c e)
      (firstDemandPriceBound A D (directDemandArcs A D) c) ∅ none
      (allowedCorridorArcs A D avoid).reverse

/-- Check the empty cut first, then test whether the available zero-price
arcs can cut all demands. Greedy pruning preserves the first zero-price
minimum. For other prices search in the original order and prune a block
when its maximal cut fails, its earliest cut succeeds, or its minimum
possible price is no smaller than the earlier incumbent. -/
@[csimp] theorem selectAvoiding_compiler_eq : @selectAvoiding = @selectAvoidingEarly := by
  funext n A D avoid c
  unfold selectAvoidingEarly
  split
  · rename_i h
    exact selectAvoiding_eq_empty A D avoid c (by simpa only [checkCut_compiler_eq] using h)
  · dsimp only
    split
    · rename_i valid
      exact selectAvoiding_eq_first_free_cut A D avoid c valid
    · exact selectAvoiding_eq_corridor_tree A D avoid c

/-- Preserve the reached priced-cut selection strategy. Count the initial
closure decisions, the greedy traversal when a free cut exists, and the
reached corridor tree otherwise. Constructing the corridor and computing a
closure or price bound have separate costs. -/
def selectAvoidingWithWork {n : Nat} (A : Adjacency n) (D : List (Edge n))
    (avoid : Finset (Edge n)) (c : Edge n → ℚ≥0) : PriceBoundSearchWork (Edge n) :=
  if checkCutClosure A D ∅ then ⟨⟨some ∅,1,1⟩,0⟩
  else
    let free := zeroPriceArcs A avoid c
    if checkClosedDemands A D free.toFinset then
      ⟨⟨some (greedyFirstCut (checkClosedDemands A D) ∅ free.reverse),free.length+2,free.length+2⟩,0⟩
    else
      let reached := corridorSearchWork A D avoid c
      ⟨⟨reached.result,reached.visits+2,reached.closureChecks+2⟩,reached.priceChecks⟩

theorem selectAvoidingWithWork_value {n : Nat} (A : Adjacency n) (D : List (Edge n))
    (avoid : Finset (Edge n)) (c : Edge n → ℚ≥0) :
    (selectAvoidingWithWork A D avoid c).result = selectAvoiding A D avoid c := by
  rw [selectAvoiding_compiler_eq]
  unfold selectAvoidingWithWork selectAvoidingEarly
  dsimp only
  split
  · rfl
  · split
    · rfl
    · exact priceBoundCutWork_result ..

def selectionBudget {n : Nat} (A : Adjacency n) (D : List (Edge n)) (avoid : Finset (Edge n)) : Nat :=
  2+max (n*n) (2^((allowedCorridorArcs A D avoid).length+1))

theorem selectAvoidingWithWork_paid {n : Nat} (A : Adjacency n) (D : List (Edge n))
    (avoid : Finset (Edge n)) (c : Edge n → ℚ≥0) :
    let work := selectAvoidingWithWork A D avoid c
    work.visits ≤ selectionBudget A D avoid ∧ work.closureChecks ≤ 2*work.visits ∧ work.priceChecks ≤ work.visits := by
  have ambient : (RetainedTapeInput.allPairs n).length = n*n := by simp [RetainedTapeInput.allPairs]
  have arcsBound : (arcs A).length ≤ n*n := (List.length_filter_le _ _).trans_eq ambient
  have allowedBound : (allowedArcs A avoid).length ≤ n*n := (List.length_filter_le _ _).trans arcsBound
  have freeBound : (zeroPriceArcs A avoid c).length ≤ n*n := (List.length_filter_le _ _).trans allowedBound
  have freeCap := freeBound.trans (Nat.le_max_left (n*n) (2^((allowedCorridorArcs A D avoid).length+1)))
  have treeCap := Nat.le_max_right (n*n) (2^((allowedCorridorArcs A D avoid).length+1))
  obtain ⟨treeVisits,treeClosure,treePrice⟩ := corridorSearchWork_bounds A D avoid c
  have visits := (Nat.le_succ _).trans (treeVisits.trans treeCap)
  dsimp only [selectAvoidingWithWork,selectionBudget]
  split
  · dsimp only
    omega
  · split <;> dsimp only <;> omega

private theorem candidates_filter_avoid {n : Nat} (A : Adjacency n) (D : List (Edge n)) (avoid : Finset (Edge n)) :
    candidates A D avoid = (candidates A D ∅).filter (fun X => decide (Disjoint X avoid)) := by
  have allowed : allowedArcs A avoid = (allowedArcs A ∅).filter (fun e => e ∉ avoid) := by
    simp [allowedArcs]
  have through : (fun ys : List (Edge n) => ys.all fun e => decide (e ∉ avoid)) =
      ((fun X => decide (Disjoint X avoid)) ∘ List.toFinset) := by
    funext ys
    apply Bool.eq_iff_iff.mpr
    simp only [List.all_eq_true,decide_eq_true_eq,Function.comp_def,Finset.disjoint_left,List.mem_toFinset]
  unfold candidates
  rw [allowed,OrderedCutFilters.sublists_filter_order,through,← List.filter_map]
  simp only [List.filter_filter,Bool.and_comm]

theorem selectAvoiding_unchanged_when_allowed {n : Nat} (A : Adjacency n) (D : List (Edge n))
    (avoid : Finset (Edge n)) (c : Edge n → ℚ≥0) {cut : Finset (Edge n)}
    (chosen : selectAvoiding A D ∅ c = some cut) (apart : Disjoint cut avoid) :
    selectAvoiding A D avoid c = some cut := by
  unfold selectAvoiding at *
  rw [candidates_filter_avoid]
  exact OrderedCutFilters.filtered_minimum _ _ _ chosen (decide_eq_true apart)

theorem selectAvoiding_price_congr {n : Nat} (A : Adjacency n) (D : List (Edge n))
    (avoid : Finset (Edge n)) (c next : Edge n → ℚ≥0)
    (same : ∀ e, e ∉ avoid → c e=next e) : selectAvoiding A D avoid c = selectAvoiding A D avoid next := by
  unfold selectAvoiding
  apply OrderedCutFilters.minimum_congr
  intro X found
  have apart := ((mem_candidates A D X avoid).mp found).2.2
  exact Finset.sum_congr rfl fun e included => same e (Finset.disjoint_left.mp apart included)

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

/-- The demand-closure predicate used for candidates already restricted to actual
arcs by the corridor search. -/
def corridorFeasible {n : ℕ} (A : Adjacency n) (D : List (Edge n)) (X : Finset (Edge n)) : Bool :=
  checkClosedDemands A D X

theorem corridorFeasible_iff {n : ℕ} (A : Adjacency n) (D : List (Edge n))
    (X : Finset (Edge n)) :
    corridorFeasible A D X = true ↔ IsIntegralEdgeCut (graph A) X {e | e ∈ D} :=
  checkClosedDemands_iff A D X

theorem corridorSearchWork_eq {n : ℕ} (A : Adjacency n) (D : List (Edge n))
    (avoid : Finset (Edge n)) (c : Edge n → ℚ≥0) :
    corridorSearchWork A D avoid c =
      priceBoundCutWork (corridorFeasible A D) (fun X => ∑ e ∈ X, c e)
        (firstDemandPriceBound A D (directDemandArcs A D) c) ∅ none
        (allowedCorridorArcs A D avoid).reverse := rfl

end DirectedFlowCutGap.RationalExactEdgeOracle
