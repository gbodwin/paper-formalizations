import DirectedFlowCutGap.AutomaticWeakLabels
import DirectedFlowCutGap.MeasuredDirectDemandMask
import DirectedFlowCutGap.MeasuredFallbackFactorSearch
import DirectedFlowCutGap.RationalInstanceEdgeFactor
import DirectedFlowCutGap.WeakDecompositionBounds

/-! The exact per-instance factor splits across weak components.
Padding a component with isolated vertices reuses the rational input format. -/
namespace DirectedFlowCutGap.WeakComponentExactFactor

open scoped BigOperators NNReal ENNReal
open BinaryFractionalWalkOracle (Adjacency graph)
open RationalEdgeThresholds (Weights weights)
open RationalInstanceEdgeFactor (least leastSupported leastSupported_eq least_valid least_le_of_factor)

noncomputable section

variable {V B : Type*} [Fintype V] [DecidableEq V] [Fintype B] [DecidableEq B]

def componentEdges (G : Digraph V) (label : V → B) (b : B) : Finset (V × V) :=
  (graphEdges G).filter fun e => label e.1 = b

omit [DecidableEq V] [Fintype B] in
private theorem component_graphEdges (G : Digraph V) (label : V → B) (b : B) :
    graphEdges (restrictEdges G (componentEdges G label b)) = componentEdges G label b := by
  ext e
  rw [mem_graphEdges]
  exact ⟨And.right,fun h => ⟨(mem_graphEdges G e).mp (Finset.mem_filter.mp h).1,h⟩⟩

omit [Fintype B] in
private theorem path_mem_component {G : Digraph V} {label : V → B}
    (same : ∀ {s t}, G.Adj s t → label s = label t)
    {s t : V} (p : SimplePath G s t) :
    p.edges ⊆ componentEdges G label (label s) := by
  have labelAt (i : Fin (p.edgeLength+1)) : label (p.vertex i) = label s := by
    induction i using Fin.induction with
    | zero => rw [p.source_eq]
    | succ i ih => exact (same (p.adjacent i)).symm.trans ih
  intro e he
  obtain ⟨i,rfl⟩ := (p.mem_edges e).mp he
  exact Finset.mem_filter.mpr ⟨p.edges_subset_graphEdges (p.edgeAt_mem_edges i),labelAt i.castSucc⟩

theorem factor_iff_components (G : Digraph V) (w : V × V → ℝ≥0) (label : V → B)
    (same : ∀ {s t}, G.Adj s t → label s = label t) (a : ℝ) (nonneg : 0 ≤ a) :
    HasEdgeRoundingFactor G w a ↔
      ∀ b, HasEdgeRoundingFactor (restrictEdges G (componentEdges G label b)) w a := by
  classical
  constructor
  · intro factor b
    let E := componentEdges G label b
    let H := restrictEdges G E
    have local_edges : graphEdges H = E := component_graphEdges G label b
    refine ⟨nonneg,fun c => ?_⟩
    let cE (e : V × V) : ℝ≥0 := if e ∈ E then c e else 0
    obtain ⟨X, xEdges, xCut, xCost⟩ := factor.round cE
    let Y := X.filter fun e => e ∈ E
    have yEdges : Y ⊆ graphEdges H := by
      rw [local_edges]
      exact fun _ h => (Finset.mem_filter.mp h).2
    refine ⟨Y,yEdges,?_⟩
    constructor
    · intro s t far p
      have len : 0 < p.edgeLength := by
        by_contra! h
        have zero : p.edges = ∅ := Finset.card_eq_zero.mp (p.card_edges.trans (Nat.eq_zero_of_le_zero h))
        have tooShort : (1 : ℝ≥0) ≤ p.edgeWeight w :=
          (coe_le_edgeDistance_iff H w s t 1).mp far p
        simp [SimplePath.edgeWeight,zero] at tooShort
      let i : Fin p.edgeLength := ⟨0,len⟩
      have source : label s = b := by
        have member : p.edgeAt i ∈ E := (p.edge_adj (p.edgeAt_mem_edges i)).2
        have zero : i.castSucc = 0 := Fin.ext rfl
        have h := (Finset.mem_filter.mp member).2
        simpa [SimplePath.edgeAt,zero,p.source_eq] using h
      have original : (s,t) ∈ edgeThresholdDemands G w := by
        apply (coe_le_edgeDistance_iff G w s t 1).mpr
        intro q
        have inside := path_mem_component same q
        rw [source] at inside
        have kept : (q.restrictTo E inside).edges = q.edges := rfl
        simpa only [SimplePath.edgeWeight,kept] using
          (coe_le_edgeDistance_iff H w s t 1).mp far (q.restrictTo E inside)
      obtain ⟨e,onPath,inX⟩ := xCut s t original p.forgetRestriction
      have member : e ∈ p.edges := by simpa [SimplePath.forgetRestriction] using onPath
      exact ⟨e,member,Finset.mem_filter.mpr ⟨inX,(p.edge_adj member).2⟩⟩
    · have yCost : edgeCutCost H c Y = edgeCutCost G cE X := by
        rw [edgeCutCost_eq_sum_of_subset _ _ yEdges,edgeCutCost_eq_sum_of_subset _ _ xEdges]
        simp [Y,cE,Finset.sum_filter]
      have fractional : weightedEdgeCost G cE w = weightedEdgeCost H c w := by
        unfold weightedEdgeCost
        rw [local_edges, show E = (graphEdges G).filter (fun e => e ∈ E) by
          ext e
          exact ⟨fun h => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp h).1,h⟩,fun h => (Finset.mem_filter.mp h).2⟩]
        simp [cE,Finset.sum_filter,ite_mul]
      rwa [yCost,← fractional]
  · intro each
    refine ⟨nonneg,fun c => ?_⟩
    choose cut contained valid bound using fun b => (each b).round c
    let E := componentEdges G label
    let H (b : B) := restrictEdges G (E b)
    have local_edges (b : B) : graphEdges (H b) = E b := component_graphEdges G label b
    have localSubset (b : B) : cut b ⊆ E b := (contained b).trans_eq (local_edges b)
    have cutDisjoint : ((Finset.univ : Finset B) : Set B).PairwiseDisjoint cut := by
      intro b _ d _ different
      exact Finset.disjoint_left.mpr fun e hB hD => different <|
        ((Finset.mem_filter.mp (localSubset b hB)).2).symm.trans
          (Finset.mem_filter.mp (localSubset d hD)).2
    let X := Finset.univ.biUnion cut
    have xEdges : X ⊆ graphEdges G := by
      intro e h
      obtain ⟨b,_,inB⟩ := Finset.mem_biUnion.mp h
      exact (Finset.mem_filter.mp (localSubset b inB)).1
    refine ⟨X,xEdges,?_,?_⟩
    · intro s t far p
      let b := label s
      have inside := path_mem_component same p
      have farLocal : (s,t) ∈ edgeThresholdDemands (H b) w := by
        apply (coe_le_edgeDistance_iff (H b) w s t 1).mpr
        intro q
        simpa only [SimplePath.edgeWeight,SimplePath.forgetRestriction,SimplePath.changeGraph_edges] using
          (coe_le_edgeDistance_iff G w s t 1).mp far q.forgetRestriction
      obtain ⟨e,onPath,inCut⟩ := valid b s t farLocal (p.restrictTo (E b) inside)
      have kept : (p.restrictTo (E b) inside).edges = p.edges := rfl
      exact ⟨e,kept ▸ onPath,
        Finset.mem_biUnion.mpr ⟨b,Finset.mem_univ _,inCut⟩⟩
    · have costSum : edgeCutCost G c X = ∑ b : B, edgeCutCost (H b) c (cut b) := by
        rw [edgeCutCost_eq_sum_of_subset _ _ xEdges,Finset.sum_biUnion cutDisjoint]
        exact Finset.sum_congr rfl fun b _ => (edgeCutCost_eq_sum_of_subset _ _ (contained b)).symm
      have weightSum : (∑ b : B, weightedEdgeCost (H b) c w) = weightedEdgeCost G c w := by
        simp only [weightedEdgeCost,local_edges,E,componentEdges]
        exact Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _
      rw [costSum,NNReal.coe_sum,← weightSum,NNReal.coe_sum,Finset.mul_sum]
      exact Finset.sum_le_sum fun b _ => bound b

end

section

/-- Retain arcs originating at vertices with the selected weak label.
If labels are constant along actual arcs, their endpoints share the label. -/
def restrictMatrix {n : Nat} (A : Adjacency n) (label : Fin n → Fin n) (b : Fin n) :
    Adjacency n :=
  Vector.ofFn fun u => Vector.ofFn fun v => A[u.val][v.val] && decide (label u = b)

private theorem restrictMatrix_graph {n : Nat} (A : Adjacency n)
    (label : Fin n → Fin n) (b : Fin n) :
    graph (restrictMatrix A label b) = restrictEdges (graph A) (componentEdges (graph A) label b) := by
  ext s t
  change (restrictMatrix A label b)[s.val][t.val] = true ↔
    (graph A).Adj s t ∧ (s,t) ∈ componentEdges (graph A) label b
  simp only [restrictMatrix,Vector.getElem_ofFn,Fin.eta,Bool.and_eq_true,decide_eq_true_eq,componentEdges,
    Finset.mem_filter,mem_graphEdges]
  change ((graph A).Adj s t ∧ label s = b) ↔ _
  tauto

private theorem noEdges_zero {n : Nat} (A : Adjacency n) (w : Weights n)
    (empty : graphEdges (graph A) = ∅) :
    HasEdgeRoundingFactor (graph A) (weights w) 0 := by
  refine ⟨le_rfl,fun c => ⟨∅,Finset.empty_subset _,?_,by simp [edgeCutCost]⟩⟩
  intro s t demand p
  have noPathEdges : p.edges = ∅ := Finset.eq_empty_iff_forall_notMem.mpr
    (fun _ h => by simpa [empty] using p.edges_subset_graphEdges h)
  have mass : (1 : ℝ≥0) ≤ p.edgeWeight (weights w) :=
    (coe_le_edgeDistance_iff (graph A) (weights w) s t 1).mp demand p
  simp [SimplePath.edgeWeight,noPathEdges] at mass

/-- Solve independently on each represented weak component and take the maximum.
Each local instance uses the same encoding with all other vertices isolated. -/
def leastByComponent {n : Nat} (A : Adjacency n) (w : Weights n) : Nat :=
  let labels := (AutomaticWeakLabels.derive A).1
  let label (u : Fin n) := labels[u.val]
  let reps := Finset.univ.image label
  reps.sup fun b => leastSupported (restrictMatrix A label b) w

theorem leastByComponent_eq {n : Nat} (A : Adjacency n) (w : Weights n) :
    leastByComponent A w = leastSupported A w := by
  let label (u : Fin n) := (AutomaticWeakLabels.derive A).1[u.val]
  let H (b : Fin n) := restrictMatrix A label b
  let reps := Finset.univ.image label
  let k := leastByComponent A w
  have same {s t} (h : (graph A).Adj s t) : label s = label t := AutomaticWeakLabels.adjacent A h
  have round (a : Nat) : HasEdgeRoundingFactor (graph A) (weights w) (a : ℝ) ↔
      ∀ b, HasEdgeRoundingFactor (graph (H b)) (weights w) (a : ℝ) := by
    simpa only [H,restrictMatrix_graph] using
      factor_iff_components (graph A) (weights w) label same (a : ℝ) (Nat.cast_nonneg _)
  apply le_antisymm
  · apply Finset.sup_le
    intro b _
    rw [leastSupported_eq,leastSupported_eq]
    exact least_le_of_factor _ _ _ ((round _).mp (least_valid A w) b)
  · rw [leastSupported_eq]
    apply least_le_of_factor
    apply (round k).mpr
    intro b
    by_cases hit : b ∈ reps
    · have le : leastSupported (H b) w ≤ k := Finset.le_sup (f := fun b => leastSupported (H b) w) hit
      have valid := least_valid (H b) w
      rw [← leastSupported_eq] at valid
      exact WeakDecomposition.edge_factor_mono valid (Nat.cast_le.mpr le)
    · have empty : graphEdges (graph (H b)) = ∅ := by
        change graphEdges (graph (restrictMatrix A label b)) = ∅
        rw [restrictMatrix_graph,component_graphEdges]
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro e h
        exact hit (Finset.mem_image.mpr ⟨e.1,Finset.mem_univ _,(Finset.mem_filter.mp h).2⟩)
      exact WeakDecomposition.edge_factor_mono (noEdges_zero _ _ empty) (Nat.cast_nonneg k)

open RationalEdgeThresholds (demands)
open RationalInstanceEdgeFactor (endpointCap emptyCutAccepted leastSupportedWithCalls)
open BinaryRational (StoredBounded)
open RationalExactEdgeOracle (Edge)

/-- A factor query that performs no exact feasibility trials. The optional
result refuses when its positive endpoint count exceeds two. -/
def smallFactor {n : Nat} (A : Adjacency n) (w : Weights n) : Option Nat × Nat :=
  let support := MeasuredFallbackSupport.build A w
  if support.cap = 0 then (some 0,support.scalarWork)
  else if support.cap ≤ 2 then
    let ds := ChargedEdgeThresholdDemands.demands A w
    let empty := StoredCorridorClosure.check A ds.1 ∅
    (some (if empty.1 then 0 else 1),support.scalarWork+ds.2+empty.2)
  else (none,support.scalarWork)

private theorem smallFactor_empty_value {n : Nat} (A : Adjacency n) (w : Weights n) :
    (StoredCorridorClosure.check A (demands A w) ∅).1 = emptyCutAccepted A w := by
  apply Bool.eq_iff_iff.mpr
  rw [StoredCorridorClosure.check_value,RationalExactEdgeOracle.corridorFeasible_iff,
    RationalInstanceEdgeFactor.emptyCutAccepted_iff]
  have demandSet : {e | e ∈ demands A w} = edgeThresholdDemands (graph A) (weights w) := by
    ext e
    exact RationalEdgeThresholds.demands_iff A w e
  rw [demandSet]

theorem smallFactor_value {n : Nat} (A : Adjacency n) (w : Weights n) :
    (smallFactor A w).1 = if endpointCap A w ≤ 2 then some (leastSupported A w) else none := by
  unfold smallFactor leastSupported leastSupportedWithCalls
  simp only [MeasuredFallbackSupport.build_cap,ChargedEdgeThresholdDemands.demands_value,smallFactor_empty_value]
  split
  · rename_i zero
    simp [zero]
  · rename_i positive
    split
    · rename_i small
      cases emptyCutAccepted A w <;> rfl
    · rfl

def smallBudget (n width : Nat) : Nat :=
  n*n*(4*(width+1))+ChargedEdgeThresholdDemands.demandBudget n width+
    StoredCorridorClosure.checkBudget n (n*n)

private theorem demandCount {n : Nat} (A : Adjacency n) (w : Weights n) :
    (demands A w).length ≤ n*n := by
  unfold demands
  exact (List.length_filter_le ..).trans_eq (by simp [List.length_flatMap])

theorem smallFactor_paid {n width : Nat} (A : Adjacency n) (w : Weights n)
    (positive : 1 ≤ width) (fit : ∀ e : Edge n, StoredBounded w[e.1.val][e.2.val] width) :
    (smallFactor A w).2 ≤ smallBudget n width := by
  have support := MeasuredFallbackSupport.build_paid A w positive fit
  have demand := ChargedEdgeThresholdDemands.demands_paid A w (fun s t => fit (s,t))
  have check := StoredCorridorClosure.check_paid A (ChargedEdgeThresholdDemands.demands A w).1 ∅
  rw [ChargedEdgeThresholdDemands.demands_value] at check
  have mono : StoredCorridorClosure.checkBudget n (demands A w).length ≤
      StoredCorridorClosure.checkBudget n (n*n) := by
    unfold StoredCorridorClosure.checkBudget
    exact Nat.add_le_add_right (Nat.add_le_add_left
      (MeasuredDirectDemandClosure.packedChecksBudget_mono le_rfl (demandCount A w)) _) _
  have closure := check.trans mono
  simp only [smallFactor,smallBudget,ChargedEdgeThresholdDemands.demands_value]
  split
  · exact support.trans (by omega)
  · split
    · exact Nat.add_le_add (Nat.add_le_add support demand) closure
    · exact support.trans (by omega)

private def measureSmallComponents {n : Nat} (A : Adjacency n) (w : Weights n)
    (label : Fin n → Fin n) : List (Fin n) → Option Nat × Nat
  | [] => (some 0,0)
  | b :: tail =>
    let here := smallFactor (restrictMatrix A label b) w
    let rest := measureSmallComponents A w label tail
    let exact := do
      let current ← here.1
      let remaining ← rest.1
      pure (max current remaining)
    (exact,here.2+rest.2)

private theorem measureSmallComponents_value {n : Nat} (A : Adjacency n) (w : Weights n)
    (label : Fin n → Fin n) (blocks : List (Fin n)) :
    let H (b : Fin n) := restrictMatrix A label b
    (measureSmallComponents A w label blocks).1 =
      if ∀ b ∈ blocks, endpointCap (H b) w ≤ 2 then
        some (blocks.toFinset.sup fun b => leastSupported (H b) w)
      else none := by
  dsimp only
  classical
  induction blocks with
  | nil => simp [measureSmallComponents]
  | cons b tail ih =>
    simp only [measureSmallComponents,smallFactor_value,ih,List.forall_mem_cons,
      List.toFinset_cons,Finset.sup_insert]
    by_cases h : endpointCap (restrictMatrix A label b) w ≤ 2 <;>
      by_cases t : ∀ c ∈ tail, endpointCap (restrictMatrix A label c) w ≤ 2 <;>
      simp [h,t]
    rw [ite_eq_left t,ite_eq_left t]
    rfl

private theorem measureSmallComponents_paid {n width : Nat} (A : Adjacency n) (w : Weights n)
    (label : Fin n → Fin n) (blocks : List (Fin n)) (positive : 1 ≤ width)
    (fit : ∀ e : Edge n, StoredBounded w[e.1.val][e.2.val] width) :
    (measureSmallComponents A w label blocks).2 ≤ blocks.length*smallBudget n width := by
  induction blocks with
  | nil => simp [measureSmallComponents]
  | cons b tail ih =>
    have here := smallFactor_paid (restrictMatrix A label b) w positive fit
    simp only [measureSmallComponents,List.length_cons,Nat.add_mul,Nat.one_mul]
    exact (Nat.add_le_add here ih).trans_eq (Nat.add_comm ..)

private def represented {n : Nat} (label : Fin n → Fin n) : List (Fin n) :=
  let reps := Finset.univ.image label
  (List.finRange n).filter fun b => decide (b ∈ reps)

private theorem represented_toFinset {n : Nat} (label : Fin n → Fin n) :
    (represented label).toFinset = Finset.univ.image label := by
  ext b
  simp [represented]

/-- Exact factor on the checked small-endpoint components, with the recorded
label, support, threshold demand and empty-cut check work. -/
def smallComponents {n : Nat} (A : Adjacency n) (w : Weights n) : Option Nat × Nat :=
  let labels := AutomaticWeakLabels.derive A
  let label (u : Fin n) := labels.1[u.val]
  let result := measureSmallComponents A w label (represented label)
  (result.1,labels.2+result.2)

theorem smallComponents_value {n : Nat} (A : Adjacency n) (w : Weights n) :
    let label (u : Fin n) := (AutomaticWeakLabels.derive A).1[u.val]
    (smallComponents A w).1 =
      if ∀ b ∈ Finset.univ.image label, endpointCap (restrictMatrix A label b) w ≤ 2
      then some (leastSupported A w) else none := by
  let label (u : Fin n) := (AutomaticWeakLabels.derive A).1[u.val]
  have mem (b : Fin n) : b ∈ represented label ↔ b ∈ Finset.univ.image label := by
    rw [← represented_toFinset label,List.mem_toFinset]
  change (measureSmallComponents A w label (represented label)).1 = _
  rw [measureSmallComponents_value,represented_toFinset]
  simp only [mem]
  have exactFactor := leastByComponent_eq A w
  rw [show (Finset.univ.image label).sup (fun b => leastSupported (restrictMatrix A label b) w) =
    leastSupported A w from exactFactor]

theorem smallComponents_paid {n width : Nat} (A : Adjacency n) (w : Weights n)
    (positive : 1 ≤ width) (fit : ∀ e : Edge n, StoredBounded w[e.1.val][e.2.val] width) :
    (smallComponents A w).2 ≤ AutomaticWeakLabels.budget n+n*smallBudget n width := by
  let label (u : Fin n) := (AutomaticWeakLabels.derive A).1[u.val]
  have count : (represented label).length ≤ n :=
    (List.length_filter_le ..).trans_eq List.length_finRange
  exact Nat.add_le_add (AutomaticWeakLabels.derive_paid A)
    ((measureSmallComponents_paid A w label (represented label) positive fit).trans
      (Nat.mul_le_mul_right _ count))

open MeasuredDirectDemandMask (table table_cell table_paid tableBudget labelEq labelEq_value
  labelEq_paid comparisonCap)

private def restrictCell {n : Nat} (A : Adjacency n) (labels : Vector (Fin n) n)
    (b s t : Fin n) : Bool × Nat :=
  let arc := BinaryVectorAccess.readMatrix A s t
  let owner := BinaryVectorAccess.read labels s
  let sameLabel := labelEq owner.1 b
  (arc.1 && sameLabel.1,arc.2+owner.2+sameLabel.2+3)

private def restriction {n : Nat} (A : Adjacency n) (labels : Vector (Fin n) n)
    (b : Fin n) : Adjacency n × Nat :=
  table (restrictCell A labels b)

private theorem restriction_value {n : Nat} (A : Adjacency n) (labels : Vector (Fin n) n)
    (b : Fin n) : (restriction A labels b).1 = restrictMatrix A (fun s => labels[s.val]) b := by
  apply Vector.ext
  intro s hs
  apply Vector.ext
  intro t ht
  have cell := table_cell (restrictCell A labels b) ⟨s,hs⟩ ⟨t,ht⟩
  simpa only [restriction,restrictMatrix,Vector.getElem_ofFn,restrictCell,
    BinaryVectorAccess.readMatrix_value,BinaryVectorAccess.read_value,labelEq_value] using cell

private def restrictionBudget (n : Nat) : Nat :=
  tableBudget n (3*BinaryVectorAccess.budget n+comparisonCap n+3)

private theorem restriction_paid {n : Nat} (A : Adjacency n) (labels : Vector (Fin n) n)
    (b : Fin n) : (restriction A labels b).2 ≤ restrictionBudget n := by
  apply table_paid
  intro s t
  have width : n.size ≤ n := Nat.size_le.mpr n.lt_two_pow_self
  have arc := BinaryVectorAccess.readMatrix_paid A s t width width
  have owner := BinaryVectorAccess.read_paid labels s width
  have compare := labelEq_paid (BinaryVectorAccess.read labels s).1 b
  simp only [restrictCell]
  omega

private def seekLabel {n : Nat} (labels : Vector (Fin n) n) (b : Fin n) :
    List (Fin n) → Bool × Nat
  | [] => (false,1)
  | s :: tail =>
    let owner := BinaryVectorAccess.read labels s
    let sameLabel := labelEq owner.1 b
    if sameLabel.1 then (true,owner.2+sameLabel.2+3)
    else
      let remaining := seekLabel labels b tail
      (remaining.1,owner.2+sameLabel.2+remaining.2+3)

private theorem seekLabel_value {n : Nat} (labels : Vector (Fin n) n) (b : Fin n)
    (vertices : List (Fin n)) :
    (seekLabel labels b vertices).1 = true ↔ ∃ s ∈ vertices, labels[s.val] = b := by
  induction vertices with
  | nil => simp [seekLabel]
  | cons s tail ih =>
    by_cases same : labels[s.val] = b <;>
      simp [seekLabel,labelEq_value,same,ih]

private def seekBudget (n count : Nat) : Nat :=
  count*(BinaryVectorAccess.budget n+comparisonCap n+3)+1

private theorem seekLabel_paid {n : Nat} (labels : Vector (Fin n) n) (b : Fin n)
    (vertices : List (Fin n)) : (seekLabel labels b vertices).2 ≤ seekBudget n vertices.length := by
  induction vertices with
  | nil => simp [seekLabel,seekBudget]
  | cons s tail ih =>
    have owner := BinaryVectorAccess.read_paid labels s (Nat.size_le.mpr n.lt_two_pow_self)
    have compare := labelEq_paid (BinaryVectorAccess.read labels s).1 b
    simp only [seekLabel,seekBudget,List.length_cons,Nat.add_mul,Nat.one_mul] at ih ⊢
    split <;> omega

private def pickLabels {n : Nat} (labels : Vector (Fin n) n) : List (Fin n) → List (Fin n) × Nat
  | [] => ([],1)
  | b :: tail =>
    let found := seekLabel labels b (List.finRange n)
    let remaining := pickLabels labels tail
    (if found.1 then b :: remaining.1 else remaining.1,found.2+remaining.2+5)

private theorem pickLabels_value {n : Nat} (labels : Vector (Fin n) n) (vertices : List (Fin n)) :
    (pickLabels labels vertices).1 =
      vertices.filter (fun b => decide (b ∈ Finset.univ.image (fun s : Fin n => labels[s.val]))) := by
  induction vertices with
  | nil => rfl
  | cons b tail ih =>
    have member : (seekLabel labels b (List.finRange n)).1 =
        decide (b ∈ Finset.univ.image (fun s : Fin n => labels[s.val])) := by
      apply Bool.eq_iff_iff.mpr
      simp [seekLabel_value,Finset.mem_image]
    simp only [pickLabels,member,ih,List.filter_cons]

private def pickBudget (n count : Nat) : Nat :=
  count*(seekBudget n n+5)+1

private theorem pickLabels_paid {n : Nat} (labels : Vector (Fin n) n) (vertices : List (Fin n)) :
    (pickLabels labels vertices).2 ≤ pickBudget n vertices.length := by
  induction vertices with
  | nil => simp [pickLabels,pickBudget]
  | cons b tail ih =>
    have seek := seekLabel_paid labels b (List.finRange n)
    simp only [List.length_finRange] at seek
    simp only [pickLabels,pickBudget,List.length_cons,Nat.add_mul,Nat.one_mul] at ih ⊢
    omega

private def runMeasuredBlocks {n : Nat} (A : Adjacency n) (w : Weights n)
    (labels : Vector (Fin n) n) : List (Fin n) → Option Nat × Nat
  | [] => (some 0,1)
  | b :: tail =>
    let matrix := restriction A labels b
    let here := smallFactor matrix.1 w
    let rest := runMeasuredBlocks A w labels tail
    let exact := do
      let current ← here.1
      let remaining ← rest.1
      pure (max current remaining)
    (exact,matrix.2+here.2+rest.2+8)

private theorem runMeasuredBlocks_value {n : Nat} (A : Adjacency n) (w : Weights n)
    (labels : Vector (Fin n) n) (blocks : List (Fin n)) :
    (runMeasuredBlocks A w labels blocks).1 =
      (measureSmallComponents A w (fun s => labels[s.val]) blocks).1 := by
  induction blocks with
  | nil => rfl
  | cons b tail ih => simp only [runMeasuredBlocks,measureSmallComponents,restriction_value,ih]

private theorem runMeasuredBlocks_paid {n width : Nat} (A : Adjacency n) (w : Weights n)
    (labels : Vector (Fin n) n) (blocks : List (Fin n)) (positive : 1 ≤ width)
    (fit : ∀ e : Edge n, StoredBounded w[e.1.val][e.2.val] width) :
    (runMeasuredBlocks A w labels blocks).2 ≤ blocks.length*(restrictionBudget n+smallBudget n width+8)+1 := by
  induction blocks with
  | nil => simp [runMeasuredBlocks]
  | cons b tail ih =>
    have restrict := restriction_paid A labels b
    have here := smallFactor_paid (restriction A labels b).1 w positive fit
    simp only [runMeasuredBlocks,List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

/-- The checked component factor with reached vector reads, label comparisons,
matrix construction, and representative scan charged in the recorded model. -/
def measuredSmallComponents {n : Nat} (A : Adjacency n) (w : Weights n) : Option Nat × Nat :=
  let labels := AutomaticWeakLabels.derive A
  let reps := pickLabels labels.1 (List.finRange n)
  let solved := runMeasuredBlocks A w labels.1 reps.1
  (solved.1,labels.2+reps.2+solved.2)

theorem measuredSmallComponents_value {n : Nat} (A : Adjacency n) (w : Weights n) :
    (measuredSmallComponents A w).1 = (smallComponents A w).1 := by
  simp only [measuredSmallComponents,smallComponents,pickLabels_value,runMeasuredBlocks_value,represented]

/-- Recorded work bound including the restriction tables and representative
scan, in the vertex count and the stored rational field width. -/
def measuredSmallBudget (n width : Nat) : Nat :=
  AutomaticWeakLabels.budget n+pickBudget n n+(n*(restrictionBudget n+smallBudget n width+8)+1)

theorem measuredSmallComponents_paid {n width : Nat} (A : Adjacency n) (w : Weights n)
    (positive : 1 ≤ width) (fit : ∀ e : Edge n, StoredBounded w[e.1.val][e.2.val] width) :
    (measuredSmallComponents A w).2 ≤ measuredSmallBudget n width := by
  let L := (AutomaticWeakLabels.derive A).1
  let reps := pickLabels L (List.finRange n)
  have scan := pickLabels_paid L (List.finRange n)
  have length : reps.1.length ≤ n := by
    rw [show reps.1 = (List.finRange n).filter (fun b => decide
        (b ∈ Finset.univ.image (fun s : Fin n => L[s.val]))) from pickLabels_value L _]
    exact (List.length_filter_le ..).trans_eq List.length_finRange
  have blocks := runMeasuredBlocks_paid A w L reps.1 positive fit
  have total := (Nat.add_le_add (AutomaticWeakLabels.derive_paid A)
    (scan.trans_eq (by rw [List.length_finRange])))
  exact Nat.add_le_add total (blocks.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ length) _))

private def checkCaps {n : Nat} (A : Adjacency n) (w : Weights n)
    (labels : Vector (Fin n) n) : List (Fin n) → Bool × Nat
  | [] => (true,1)
  | b :: tail =>
    let block := restriction A labels b
    let support := MeasuredFallbackSupport.build block.1 w
    let more := checkCaps A w labels tail
    (decide (support.cap ≤ 2) && more.1,block.2+support.scalarWork+more.2+5)

private theorem checkCaps_value {n : Nat} (A : Adjacency n) (w : Weights n)
    (labels : Vector (Fin n) n) (blocks : List (Fin n)) :
    (checkCaps A w labels blocks).1 = true ↔
      ∀ b ∈ blocks, endpointCap (restrictMatrix A (fun s => labels[s.val]) b) w ≤ 2 := by
  induction blocks with
  | nil => simp [checkCaps]
  | cons b tail ih =>
    simp only [checkCaps,Bool.and_eq_true,decide_eq_true_eq,MeasuredFallbackSupport.build_cap,
      restriction_value,ih,List.forall_mem_cons]

private theorem checkCaps_paid {n width : Nat} (A : Adjacency n) (w : Weights n)
    (labels : Vector (Fin n) n) (blocks : List (Fin n)) (positive : 1 ≤ width)
    (fit : ∀ e : Edge n, StoredBounded w[e.1.val][e.2.val] width) :
    (checkCaps A w labels blocks).2 ≤ blocks.length*(restrictionBudget n+n*n*(4*(width+1))+5)+1 := by
  induction blocks with
  | nil => simp [checkCaps]
  | cons b tail ih =>
    have matrix := restriction_paid A labels b
    have support := MeasuredFallbackSupport.build_paid (restriction A labels b).1 w positive fit
    simp only [checkCaps,List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

private def checkAllEmpty {n : Nat} (A : Adjacency n) (w : Weights n) : Bool × Nat :=
  let ds := ChargedEdgeThresholdDemands.demands A w
  let check := StoredCorridorClosure.check A ds.1 ∅
  (check.1,ds.2+check.2)

private theorem checkAllEmpty_value {n : Nat} (A : Adjacency n) (w : Weights n) :
    (checkAllEmpty A w).1 = emptyCutAccepted A w := by
  simp only [checkAllEmpty,ChargedEdgeThresholdDemands.demands_value,smallFactor_empty_value]

private theorem checkAllEmpty_paid {n width : Nat} (A : Adjacency n) (w : Weights n)
    (fit : ∀ e : Edge n, StoredBounded w[e.1.val][e.2.val] width) :
    (checkAllEmpty A w).2 ≤ ChargedEdgeThresholdDemands.demandBudget n width+
      StoredCorridorClosure.checkBudget n (n*n) := by
  have ds := ChargedEdgeThresholdDemands.demands_paid A w (fun s t => fit (s,t))
  have ready := StoredCorridorClosure.check_paid A (ChargedEdgeThresholdDemands.demands A w).1 ∅
  have count : (ChargedEdgeThresholdDemands.demands A w).1.length ≤ n*n := by
    rw [ChargedEdgeThresholdDemands.demands_value]
    exact demandCount A w
  have mono : StoredCorridorClosure.checkBudget n (ChargedEdgeThresholdDemands.demands A w).1.length ≤
      StoredCorridorClosure.checkBudget n (n*n) := by
    unfold StoredCorridorClosure.checkBudget
    exact Nat.add_le_add_right (Nat.add_le_add_left
      (MeasuredDirectDemandClosure.packedChecksBudget_mono le_rfl count) _) _
  exact Nat.add_le_add ds (ready.trans mono)

/-- Check the positive endpoint guard on each component, then compute
threshold demands and empty-cut feasibility only once on the original graph. -/
def sharedSmallComponents {n : Nat} (A : Adjacency n) (w : Weights n) : Option Nat × Nat :=
  let labels := AutomaticWeakLabels.derive A
  let vertices := pickLabels labels.1 (List.finRange n)
  let passed := checkCaps A w labels.1 vertices.1
  let preparation := labels.2+vertices.2+passed.2
  if passed.1 then
    let empty := checkAllEmpty A w
    (some (if empty.1 then 0 else 1),preparation+empty.2+4)
  else (none,preparation+4)

theorem sharedSmallComponents_value {n : Nat} (A : Adjacency n) (w : Weights n) :
    (sharedSmallComponents A w).1 = (measuredSmallComponents A w).1 := by
  rw [measuredSmallComponents_value,smallComponents_value]
  let L := (AutomaticWeakLabels.derive A).1
  let label (s : Fin n) := L[s.val]
  let labels := (pickLabels L (List.finRange n)).1
  let gate := (checkCaps A w L labels).1
  have listed : labels = represented label := pickLabels_value L _
  have membership (b : Fin n) : b ∈ labels ↔ b ∈ Finset.univ.image label := by
    rw [listed,← represented_toFinset label,List.mem_toFinset]
  have condition : gate = true ↔
      ∀ b ∈ Finset.univ.image label, endpointCap (restrictMatrix A label b) w ≤ 2 := by
    simp only [gate,checkCaps_value,membership,label]
  have gate_eq : (checkCaps A w (AutomaticWeakLabels.derive A).1
      (pickLabels (AutomaticWeakLabels.derive A).1 (List.finRange n)).1).1 = gate := rfl
  simp only [sharedSmallComponents,gate_eq]
  cases pass : gate with
  | false =>
    have refusal := fun passes => Bool.false_ne_true (pass.symm.trans (condition.mpr passes))
    simp only [Bool.false_eq_true,ite_false]
    exact (ite_eq_right refusal).symm
  | true =>
    have passes := condition.mp pass
    have small : leastSupported A w ≤ 1 := by
      rw [← leastByComponent_eq]
      apply Finset.sup_le
      intro b mem
      rw [leastSupported_eq]
      exact RationalInstanceEdgeFactor.least_le_one_of_endpointCap_le_two _ _ (passes b mem)
    have result : (if (checkAllEmpty A w).1 then 0 else 1) = leastSupported A w := by
      rw [checkAllEmpty_value]
      cases empty : emptyCutAccepted A w with
      | true =>
        simpa only [ite_true,leastSupported_eq] using
          ((RationalInstanceEdgeFactor.emptyCutAccepted_zero A w).mp empty).symm
      | false =>
        have nonzero : leastSupported A w ≠ 0 := by
          intro zero
          have leastZero : least A w = 0 := (leastSupported_eq A w).symm.trans zero
          exact Bool.false_ne_true
            (empty.symm.trans ((RationalInstanceEdgeFactor.emptyCutAccepted_zero A w).mpr leastZero))
        simp only [ite_false,Bool.false_eq_true]
        omega
    rw [ite_eq_left rfl,ite_eq_left passes]
    exact congrArg some result

def sharedSmallBudget (n width : Nat) : Nat :=
  AutomaticWeakLabels.budget n+pickBudget n n+
    (n*(restrictionBudget n+n*n*(4*(width+1))+5)+1)+
    (ChargedEdgeThresholdDemands.demandBudget n width+StoredCorridorClosure.checkBudget n (n*n))+4

theorem sharedSmallComponents_paid {n width : Nat} (A : Adjacency n) (w : Weights n)
    (positive : 1 ≤ width) (fit : ∀ e : Edge n, StoredBounded w[e.1.val][e.2.val] width) :
    (sharedSmallComponents A w).2 ≤ sharedSmallBudget n width := by
  let L := (AutomaticWeakLabels.derive A).1
  let reps := pickLabels L (List.finRange n)
  have scan := pickLabels_paid L (List.finRange n)
  rw [List.length_finRange] at scan
  have length : reps.1.length ≤ n := by
    rw [show reps.1 = (List.finRange n).filter (fun b => decide
        (b ∈ Finset.univ.image (fun s : Fin n => L[s.val]))) from pickLabels_value L _]
    exact (List.length_filter_le ..).trans_eq List.length_finRange
  have caps := (checkCaps_paid A w L reps.1 positive fit).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ length) _)
  have paid := checkAllEmpty_paid A w fit
  have labels := AutomaticWeakLabels.derive_paid A
  have initial := Nat.add_le_add (Nat.add_le_add labels scan) caps
  unfold sharedSmallComponents sharedSmallBudget
  dsimp only
  split
  · exact Nat.add_le_add_right (Nat.add_le_add initial paid) _
  · exact Nat.add_le_add_right (initial.trans (Nat.le_add_right ..)) _

end

end DirectedFlowCutGap.WeakComponentExactFactor
