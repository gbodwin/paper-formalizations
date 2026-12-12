import DirectedFlowCutGap.RationalQuadraticCorridorGuard

/-! Construct a rational cut list after the quadratic corridor guard accepts.
The finite pricing implementation is the existing exhaustive oracle. -/
namespace DirectedFlowCutGap.RationalQuadraticCorridorFamily

open scoped BigOperators NNReal NNRat
open BinaryFractionalWalkOracle (Adjacency graph)
open RationalEdgeThresholds (Weights weights demands_iff)
open RationalEdgeDecomposition (Good originalTotal originalWeight originalWeight_eq weightQ)
open RationalQuadraticCorridorGuard
open RationalTunableEdgeFamily (factorTunedFamilyUsing factorTunedFamilyUsing_spec originalTotal_value processed)
open ExactFlowCutGap

private abbrev Edge (n : ℕ) := Fin n × Fin n

def paidArcs {n : ℕ} (A : Adjacency n) (w : Weights n) (a : ℕ) : Finset (Edge n) :=
  Finset.univ.filter fun e => A[e.1.val][e.2.val] &&
    decide (1 ≤ 40 * (a : ℚ≥0) * weightQ w e)

theorem paidArcs_value {n : ℕ} (A : Adjacency n) (w : Weights n) (a : ℕ) :
    paidArcs A w a = heavyEdges (graph A) (weights w) (40 * (a : ℝ)) := by
  ext e
  simp only [paidArcs,Finset.mem_filter,Finset.mem_univ,true_and,Bool.and_eq_true,
    decide_eq_true_eq,mem_heavyEdges,mem_graphEdges]
  change _ ∧ _ ↔ A[e.1.val][e.2.val] = true ∧
    1 ≤ 40 * (a : ℝ) * ((weightQ w e : ℝ≥0) : ℝ)
  norm_cast

private def cutsOnUsing {n : ℕ} (A : Adjacency n) (w : Weights n) (a multiplier : ℕ)
    (K : Finset (Edge n)) (oracle : (Edge n → ℚ≥0) → Finset (Edge n)) : List (Finset (Edge n)) :=
  let P := paidArcs A w a
  (factorTunedFamilyUsing (a * multiplier) (adjacencyFromArcs K) w (5 * a) oracle).cuts.map fun X => X ∪ P

private def cutsOn {n : ℕ} (A : Adjacency n) (w : Weights n) (a multiplier : ℕ)
    (K : Finset (Edge n)) : List (Finset (Edge n)) :=
  cutsOnUsing A w a multiplier K (RationalExactEdgeOracle.run (adjacencyFromArcs K) (processed (a * multiplier) w))

def cutsUsing {n : ℕ} (A : Adjacency n) (w : Weights n) (a multiplier : ℕ)
    (oracle : (Edge n → ℚ≥0) → Finset (Edge n)) : List (Finset (Edge n)) :=
  cutsOnUsing A w a multiplier (keptArcs A w a) oracle

def cuts {n : ℕ} (A : Adjacency n) (w : Weights n) (a multiplier : ℕ) : List (Finset (Edge n)) :=
  cutsOn A w a multiplier (keptArcs A w a)

private def runUsing {n : ℕ}
    (test : Finset (Edge n) → (Edge n → ℚ≥0) → ℚ≥0 → ℕ → Bool) (A : Adjacency n) (w : Weights n) (a multiplier : ℕ) : Option (List (Finset (Edge n))) :=
  let W := originalTotal A w
  if 0 < a ∧ 0 < multiplier ∧ 1 ≤ W then
    let K := keptArcs A w a
    if test K (weightQ (processed (a * multiplier) w)) W a
    then some (cutsOn A w a multiplier K)
    else none
  else none

def run {n : ℕ} (A : Adjacency n) (w : Weights n) (a multiplier : ℕ) :
    Option (List (Finset (Edge n))) :=
  runUsing quadraticTest A w a multiplier

def runClipped {n : ℕ} (A : Adjacency n) (w : Weights n) (a multiplier : ℕ) :
    Option (List (Finset (Edge n))) :=
  runUsing SortedClippedQuadraticTest.test A w a multiplier

private theorem corridor_le {n a : ℕ} (A : Adjacency n) (w : Weights n) :
    graphEdges (graph (corridorAdjacency A w a)) ⊆ graphEdges (graph A) := by
  rw [corridorAdjacency_graph,lightAdjacency_graph]
  intro e present
  exact (mem_graphEdges _ _).mpr ((mem_graphEdges _ _).mp present).1.1

private theorem join_good {n a : ℕ} (A : Adjacency n) (w : Weights n) (X : Finset (Edge n))
    (valid : Good (corridorAdjacency A w a) w X) : Good A w (X ∪ paidArcs A w a) := by
  classical
  rw [paidArcs_value]
  let G := graph A
  let v := weights w
  let P := heavyEdges G v (40 * (a : ℝ))
  let B := corridorAdjacency A w a
  let R := edgeDeletedGraph G P
  let K := keptArcs A w a
  have graphEq : graph B = restrictEdges R K := by
    rw [corridorAdjacency_graph,lightAdjacency_graph]
  have subsetP : P ⊆ graphEdges G := fun e present => ((mem_heavyEdges G v _ e).mp present).1
  refine ⟨Finset.union_subset (valid.1.trans (corridor_le A w)) subsetP, ?_⟩
  intro s t demand path
  have original := (demands_iff A w (s,t)).mp demand
  by_cases hit : ∃ e ∈ path.edges, e ∈ P
  · obtain ⟨e,onPath,paid⟩ := hit
    exact ⟨e,onPath,Finset.mem_union_right _ paid⟩
  · have avoids : path.EdgeAvoids P := fun e onPath paid => hit ⟨e,onPath,paid⟩
    let remaining := path.liftEdgeAvoiding P avoids
    let kept := remaining.restrictTo K (residual_paths_in_corridor A w original remaining)
    have far : (s,t) ∈ edgeThresholdDemands (graph B) v := by
      apply (coe_le_edgeDistance_iff _ _ _ _ 1).mpr
      rw [graphEq]
      intro q
      exact (coe_le_edgeDistance_iff G v s t 1).mp original q.forgetRestriction.forgetEdgeDeletion
    have hit := valid.2 s t ((demands_iff B w (s,t)).mpr far)
    rw [graphEq] at hit
    obtain ⟨e,onPath,inside⟩ := hit kept
    exact ⟨e,onPath,Finset.mem_union_left _ inside⟩

/-- Transfer a checked list on the corridor using only its length, validity
and marginals. No comparison to the universal factor enters this step. -/
theorem cuts_spec_of_trace {n a multiplier : ℕ}
    (A : Adjacency n) (w : Weights n) (aPos : 0 < a) (aLe : a ≤ n)
    (L : List (Finset (Edge n)))
    (length : L.length = RationalWeakFamily.factorRounds (n*(a*multiplier))
      (originalTotal (corridorAdjacency A w a) w) (5*a))
    (valid : ∀ X ∈ L, Good (corridorAdjacency A w a) w X)
    (marginal : ∀ e, (L.countP (fun X => decide (e ∈ X)) : ℝ) / (L.length : ℝ) ≤
      8*(originalWeight (corridorAdjacency A w a) w e : ℝ)*((5*a : ℕ) : ℝ)) :
    let L := L.map (fun X => X ∪ paidArcs A w a)
    0 < L.length ∧
      L.length ≤ 2*(n*multiplier)*
        (⌈RationalWeakFamily.edgeMagnitude (n*(n*multiplier)) (originalTotal A w)⌉₊).size+1 ∧
      (∀ X ∈ L, Good A w X) ∧
      ∀ e, (L.countP (fun X => decide (e ∈ X)) : ℝ) / (L.length : ℝ) ≤
        40 * (a : ℝ) * (weights w e : ℝ) := by
  classical
  let B := corridorAdjacency A w a
  let P := paidArcs A w a
  let k := a * multiplier
  let b := 5 * a
  have bPos : 0 < b := by dsimp only [b]; omega
  change L.length = RationalWeakFamily.factorRounds (n*k) (originalTotal B w) b at length
  have present : 0 < L.length := by
    rw [length]
    unfold RationalWeakFamily.factorRounds
    omega
  have total : originalTotal B w ≤ originalTotal A w := by
    rw [← NNRat.cast_le (K := ℝ≥0),originalTotal_value,originalTotal_value]
    exact Finset.sum_le_sum_of_subset (corridor_le A w)
  have fits : n*k ≤ (n*multiplier)*b := by
    dsimp only [k,b]
    rw [mul_comm a multiplier,Nat.mul_assoc]
    gcongr
    omega
  have cap : n*k ≤ n*(n*multiplier) := by
    dsimp only [k]
    gcongr
  have logs : (⌈RationalWeakFamily.edgeMagnitude (n*k) (originalTotal B w)⌉₊).size ≤
      (⌈RationalWeakFamily.edgeMagnitude (n*(n*multiplier)) (originalTotal A w)⌉₊).size := by
    apply Nat.size_le_size
    apply Nat.ceil_le_ceil
    unfold RationalWeakFamily.edgeMagnitude
    gcongr
  have short : L.length ≤ 2*(n*multiplier)*
      (⌈RationalWeakFamily.edgeMagnitude (n*(n*multiplier)) (originalTotal A w)⌉₊).size+1 := by
    rw [length]
    exact (RationalWeakFamily.factorRounds_le_of_floorScale bPos fits _).trans
      (Nat.add_le_add_right (Nat.mul_le_mul_left _ logs) 1)
  dsimp only
  simp only [List.length_map]
  refine ⟨present,short,?_,?_⟩
  · intro X member
    obtain ⟨cut,inside,rfl⟩ := List.mem_map.mp member
    exact join_good A w cut (valid cut inside)
  · intro e
    change ((L.map fun X => X ∪ P).countP (fun X => decide (e ∈ X)) : ℝ) /
      (L.length : ℝ) ≤ 40 * (a : ℝ) * (weights w e : ℝ)
    by_cases selected : e ∈ P
    · have paid := ((mem_heavyEdges (graph A) (weights w) _ e).mp
        (show e ∈ heavyEdges (graph A) (weights w) (40 * (a : ℝ)) from
          paidArcs_value A w a ▸ selected)).2
      have lengthPos : (0 : ℝ) < (L.length : ℝ) := Nat.cast_pos.mpr present
      simp only [List.countP_map,Function.comp_def,Finset.mem_union,selected,or_true,
        decide_true,List.countP_true]
      rw [div_self lengthPos.ne']
      exact paid
    · simp only [List.countP_map,Function.comp_def,Finset.mem_union,selected,or_false]
      have bound : (originalWeight B w e : ℝ) ≤ (weights w e : ℝ) := by
        change ((originalWeight B w e : ℝ≥0) : ℝ) ≤ _
        rw [originalWeight_eq]
        by_cases here : (graph B).Adj e.1 e.2
        · rw [actualEdgeWeight_of_adj _ _ here]
        · rw [actualEdgeWeight_of_not_adj _ _ here]
          positivity
      refine (marginal e).trans ?_
      push_cast
      have multiplied := mul_le_mul_of_nonneg_right bound (by positivity : (0 : ℝ) ≤ 40*(a : ℝ))
      nlinarith

theorem cuts_spec_using {n a multiplier : ℕ} (vertices : 2 ≤ n) (positive : 0 < multiplier)
    (A : Adjacency n) (w : Weights n) (aPos : 0 < a) (aLe : a ≤ n)
    (certified : HasEdgeRoundingFactor (graph (corridorAdjacency A w a))
      (weights (processed (a * multiplier) w)) ((5 * a : Nat) : ℝ))
    (oracle : (Edge n → ℚ≥0) → Finset (Edge n))
    (correct : ∀ c, Good (corridorAdjacency A w a) (processed (a * multiplier) w) (oracle c) ∧
      (∑ e ∈ oracle c,c e) ≤ ((5*a : Nat) : ℚ≥0)*
        ∑ e,c e*originalWeight (corridorAdjacency A w a) (processed (a * multiplier) w) e) :
    let L := cutsUsing A w a multiplier oracle
    0 < L.length ∧
      L.length ≤ 2*(n*multiplier)*
        (⌈RationalWeakFamily.edgeMagnitude (n*(n*multiplier)) (originalTotal A w)⌉₊).size+1 ∧
      (∀ X ∈ L, Good A w X) ∧
      ∀ e, (L.countP (fun X => decide (e ∈ X)) : ℝ) / (L.length : ℝ) ≤
        40 * (a : ℝ) * (weights w e : ℝ) := by
  obtain ⟨length,valid,marginal⟩ := factorTunedFamilyUsing_spec
    (by omega : 0 < n) (Nat.mul_pos aPos positive) (by omega : 0 < 5*a)
    (corridorAdjacency A w a) w certified oracle correct
  exact cuts_spec_of_trace (multiplier := multiplier) A w aPos aLe _ length valid marginal

theorem cuts_spec_of_factor_upper {n a multiplier : ℕ} (vertices : 2 ≤ n) (positive : 0 < multiplier)
    (A : Adjacency n) (w : Weights n) (aPos : 0 < a) (aLe : a ≤ n)
    (certified : HasEdgeRoundingFactor (graph (corridorAdjacency A w a))
      (weights (processed (a * multiplier) w)) ((5 * a : Nat) : ℝ)) :
    let L := cuts A w a multiplier
    0 < L.length ∧
      L.length ≤ 2*(n*multiplier)*
        (⌈RationalWeakFamily.edgeMagnitude (n*(n*multiplier)) (originalTotal A w)⌉₊).size+1 ∧
      (∀ X ∈ L, Good A w X) ∧
      ∀ e, (L.countP (fun X => decide (e ∈ X)) : ℝ) / (L.length : ℝ) ≤
        40 * (a : ℝ) * (weights w e : ℝ) := by
  have typed : HasEdgeRoundingFactor (graph (corridorAdjacency A w a))
      (weights (processed (a * multiplier) w)) (((5*a : Nat) : ℚ≥0) : ℝ) := by
    simpa only [NNRat.cast_natCast] using certified
  exact cuts_spec_using vertices positive A w aPos aLe certified _
    (fun c => RationalExactEdgeOracle.run_spec (corridorAdjacency A w a) (processed (a * multiplier) w)
      c ((5*a : Nat) : ℚ≥0) typed)

theorem cuts_spec_of_factor {n a multiplier : ℕ} (vertices : 2 ≤ n) (positive : 0 < multiplier)
    (A : Adjacency n) (w : Weights n) (unit : 1 ≤ originalTotal A w)
    (factor : a = efg n (totalEdgeWeight (graph A) (weights w)))
    (certified : HasEdgeRoundingFactor (graph (corridorAdjacency A w a))
      (weights (processed (a * multiplier) w)) ((5 * a : Nat) : ℝ)) :
    let L := cuts A w a multiplier
    0 < L.length ∧
      L.length ≤ 2*(n*multiplier)*
        (⌈RationalWeakFamily.edgeMagnitude (n*(n*multiplier)) (originalTotal A w)⌉₊).size+1 ∧
      (∀ X ∈ L, Good A w X) ∧
      ∀ e, (L.countP (fun X => decide (e ∈ X)) : ℝ) / (L.length : ℝ) ≤
        40 * (a : ℝ) * (weights w e : ℝ) := by
  have aPos : 0 < a := by
    rw [factor]
    apply efg_pos_of_big_budget vertices
    rw [← originalTotal_value]
    exact_mod_cast unit
  have aLe : a ≤ n := by
    rw [factor]
    exact (efg_le_path_length _ _).trans (Nat.sub_le ..)
  exact cuts_spec_of_factor_upper vertices positive A w aPos aLe certified

theorem cuts_spec {n a multiplier : ℕ} (vertices : 2 ≤ n) (positive : 0 < multiplier)
    (A : Adjacency n) (w : Weights n) (unit : 1 ≤ originalTotal A w)
    (factor : a = efg n (totalEdgeWeight (graph A) (weights w)))
    (accepted : guard A w a multiplier = true) :
    let L := cuts A w a multiplier
    0 < L.length ∧
      L.length ≤ 2*(n*multiplier)*
        (⌈RationalWeakFamily.edgeMagnitude (n*(n*multiplier)) (originalTotal A w)⌉₊).size+1 ∧
      (∀ X ∈ L, Good A w X) ∧
      ∀ e, (L.countP (fun X => decide (e ∈ X)) : ℝ) / (L.length : ℝ) ≤
        40 * (a : ℝ) * (weights w e : ℝ) :=
  cuts_spec_of_factor vertices positive A w unit factor
    (guard_factor vertices positive A w unit factor accepted)

theorem clipped_cuts_spec {n a multiplier : ℕ} (vertices : 2 ≤ n) (positive : 0 < multiplier)
    (A : Adjacency n) (w : Weights n) (unit : 1 ≤ originalTotal A w)
    (factor : a = efg n (totalEdgeWeight (graph A) (weights w)))
    (accepted : clippedGuard A w a multiplier = true) :
    let L := cuts A w a multiplier
    0 < L.length ∧
      L.length ≤ 2*(n*multiplier)*
        (⌈RationalWeakFamily.edgeMagnitude (n*(n*multiplier)) (originalTotal A w)⌉₊).size+1 ∧
      (∀ X ∈ L, Good A w X) ∧
      ∀ e, (L.countP (fun X => decide (e ∈ X)) : ℝ) / (L.length : ℝ) ≤
        40 * (a : ℝ) * (weights w e : ℝ) :=
  cuts_spec_of_factor vertices positive A w unit factor
    (clippedGuard_factor vertices positive A w unit factor accepted)

theorem clipped_cuts_spec_of_upper {n a multiplier : ℕ} (vertices : 2 ≤ n) (positive : 0 < multiplier)
    (A : Adjacency n) (w : Weights n) (unit : 1 ≤ originalTotal A w)
    (upper : efg n (totalEdgeWeight (graph A) (weights w)) ≤ a) (bounded : a ≤ n)
    (accepted : clippedGuard A w a multiplier = true) :
    let L := cuts A w a multiplier
    0 < L.length ∧
      L.length ≤ 2*(n*multiplier)*
        (⌈RationalWeakFamily.edgeMagnitude (n*(n*multiplier)) (originalTotal A w)⌉₊).size+1 ∧
      (∀ X ∈ L, Good A w X) ∧
      ∀ e, (L.countP (fun X => decide (e ∈ X)) : ℝ) / (L.length : ℝ) ≤
        40 * (a : ℝ) * (weights w e : ℝ) := by
  have W : 1 ≤ totalEdgeWeight (graph A) (weights w) := by
    rw [← originalTotal_value]
    exact_mod_cast unit
  have aPos : 0 < a := (efg_pos_of_big_budget vertices W).trans_le upper
  exact cuts_spec_of_factor_upper vertices positive A w aPos bounded
    (clippedGuard_factor_of_upper vertices positive A w unit upper accepted)

theorem clipped_cuts_using_of_upper {n a multiplier : ℕ} (vertices : 2 ≤ n) (positive : 0 < multiplier)
    (A : Adjacency n) (w : Weights n) (unit : 1 ≤ originalTotal A w)
    (upper : efg n (totalEdgeWeight (graph A) (weights w)) ≤ a) (bounded : a ≤ n)
    (accepted : clippedGuard A w a multiplier = true)
    (oracle : (Edge n → ℚ≥0) → Finset (Edge n))
    (correct : ∀ c, Good (corridorAdjacency A w a) (processed (a * multiplier) w) (oracle c) ∧
      (∑ e ∈ oracle c,c e) ≤ ((5*a : Nat) : ℚ≥0)*
        ∑ e,c e*originalWeight (corridorAdjacency A w a) (processed (a * multiplier) w) e) :
    let L := cutsUsing A w a multiplier oracle
    0 < L.length ∧
      L.length ≤ 2*(n*multiplier)*
        (⌈RationalWeakFamily.edgeMagnitude (n*(n*multiplier)) (originalTotal A w)⌉₊).size+1 ∧
      (∀ X ∈ L, Good A w X) ∧
      ∀ e, (L.countP (fun X => decide (e ∈ X)) : ℝ) / (L.length : ℝ) ≤
        40 * (a : ℝ) * (weights w e : ℝ) := by
  have W : 1 ≤ totalEdgeWeight (graph A) (weights w) := by
    rw [← originalTotal_value]
    exact_mod_cast unit
  have aPos : 0 < a := (efg_pos_of_big_budget vertices W).trans_le upper
  exact cuts_spec_using vertices positive A w aPos bounded
    (clippedGuard_factor_of_upper vertices positive A w unit upper accepted) oracle correct

theorem run_accepts {n a multiplier : ℕ} (vertices : 2 ≤ n) (positive : 0 < multiplier)
    (A : Adjacency n) (w : Weights n) (unit : 1 ≤ originalTotal A w)
    (factor : a = efg n (totalEdgeWeight (graph A) (weights w)))
    (accepted : guard A w a multiplier = true) :
    run A w a multiplier = some (cuts A w a multiplier) := by
  have aPos : 0 < a := by
    rw [factor]
    apply efg_pos_of_big_budget vertices
    rw [← originalTotal_value]
    exact_mod_cast unit
  have test := accepted
  unfold RationalQuadraticCorridorGuard.guard at test
  simp [run,runUsing,aPos,positive,unit,test,cuts]

theorem run_returns {n : ℕ} (A : Adjacency n) (w : Weights n) (a multiplier : ℕ)
    {L : List (Finset (Edge n))} (returned : run A w a multiplier = some L) :
    guard A w a multiplier = true ∧ L = cuts A w a multiplier := by
  unfold run runUsing at returned
  dsimp only at returned
  split at returned
  · split at returned
    · rename_i admitted
      exact ⟨admitted,(Option.some.inj returned).symm⟩
    · cases returned
  · cases returned

theorem runClipped_accepts_at_factor {n a multiplier : ℕ}
    (aPos : 0 < a) (positive : 0 < multiplier)
    (A : Adjacency n) (w : Weights n) (unit : 1 ≤ originalTotal A w)
    (accepted : clippedGuard A w a multiplier = true) :
    runClipped A w a multiplier = some (cuts A w a multiplier) := by
  have test := accepted
  unfold RationalQuadraticCorridorGuard.clippedGuard at test
  simp [runClipped,runUsing,aPos,positive,unit,test,cuts]

theorem runClipped_accepts {n a multiplier : ℕ} (vertices : 2 ≤ n) (positive : 0 < multiplier)
    (A : Adjacency n) (w : Weights n) (unit : 1 ≤ originalTotal A w)
    (factor : a = efg n (totalEdgeWeight (graph A) (weights w)))
    (accepted : clippedGuard A w a multiplier = true) :
    runClipped A w a multiplier = some (cuts A w a multiplier) := by
  have aPos : 0 < a := by
    rw [factor]
    apply efg_pos_of_big_budget vertices
    rw [← originalTotal_value]
    exact_mod_cast unit
  exact runClipped_accepts_at_factor aPos positive A w unit accepted

theorem runClipped_returns {n : ℕ} (A : Adjacency n) (w : Weights n) (a multiplier : ℕ)
    {L : List (Finset (Edge n))} (returned : runClipped A w a multiplier = some L) :
    clippedGuard A w a multiplier = true ∧ L = cuts A w a multiplier := by
  unfold runClipped runUsing at returned
  dsimp only at returned
  split at returned
  · split at returned
    · rename_i admitted
      exact ⟨admitted,(Option.some.inj returned).symm⟩
    · cases returned
  · cases returned

end DirectedFlowCutGap.RationalQuadraticCorridorFamily
