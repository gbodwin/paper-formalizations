import DirectedFlowCutGap.RationalCheckedReplacementRoutes
import DirectedFlowCutGap.RationalZeroBypassEdgeFamily

/-! On a certified replacement graph, retain its paid-corridor family
and lift each selected cut at the original total and universal factor. -/
namespace DirectedFlowCutGap.RationalCheckedReplacementFamily

open scoped NNReal NNRat BigOperators
open BinaryFractionalWalkOracle (Adjacency graph)
open RationalEdgeThresholds (Weights weights)
open RationalExactEdgeOracle (Edge)
open RationalEdgeDecomposition (Good originalWeight originalWeight_eq originalTotal)
open RationalCheckedReplacementRoutes
open ExactFlowCutGap (efg efg_mono_weight)

variable {n : Nat}

/-- Share one checked route table across all lifted cuts. -/
def cuts (A H : Adjacency n) (w : Weights n) : Option (List (Finset (Edge n))) :=
  let routes := prepare H w
  if acceptsPrepared A H routes then
    some ((RationalZeroBypassEdgeFamily.cuts H w).map (liftCutPrepared A routes))
  else none

private theorem cuts_eq (A H : Adjacency n) (w : Weights n) {L : List (Finset (Edge n))}
    (accepted : cuts A H w = some L) :
    accepts A H w = true ∧ L = (RationalZeroBypassEdgeFamily.cuts H w).map (liftCut A H w) := by
  unfold cuts at accepted
  dsimp only at accepted
  split at accepted
  · exact ⟨‹_›,(Option.some.inj accepted).symm⟩
  · cases accepted

private theorem total_le (A H : Adjacency n) (w : Weights n) (accepted : accepts A H w = true) :
    totalEdgeWeight (graph H) (weights w) ≤ totalEdgeWeight (graph A) (weights w) :=
  Finset.sum_le_sum_of_subset (accepts_sound A H w accepted).1

private theorem universal_le (A H : Adjacency n) (w : Weights n) (accepted : accepts A H w = true) :
    efg n (totalEdgeWeight (graph H) (weights w)) ≤ efg n (totalEdgeWeight (graph A) (weights w)) := by
  by_cases positive : 0 < n
  · exact efg_mono_weight positive (total_le A H w accepted)
  · have zero : n = 0 := by omega
    subst n
    have total (G : Digraph (Fin 0)) : totalEdgeWeight G (weights w) = 0 := by
      have arcs : graphEdges G = ∅ := by ext e; exact Fin.elim0 e.1
      simp [totalEdgeWeight,arcs]
    rw [total,total]

private theorem weight_le (H : Adjacency n) (w : Weights n) (e : Edge n) :
    (originalWeight H w e : ℝ) ≤ (weights w e : ℝ) := by
  have eq := congrArg (fun q : ℝ≥0 => (q : ℝ)) (originalWeight_eq H w e)
  have bound : actualEdgeWeight (graph H) (weights w) e ≤ weights w e := by
    by_cases actual : (graph H).Adj e.1 e.2
    · rw [actualEdgeWeight_of_adj _ _ actual]
    · rw [actualEdgeWeight_of_not_adj _ _ actual]
      exact zero_le
  exact eq.trans_le (NNReal.coe_le_coe.mpr bound)

theorem cuts_spec (A H : Adjacency n) (w : Weights n) {L : List (Finset (Edge n))}
    (accepted : cuts A H w = some L) :
    (∀ X ∈ L, Good A w X) ∧ ∀ e,
      (L.countP (fun X => decide (e ∈ X)) : ℝ) / L.length ≤
        8*(originalWeight A w e : ℝ)*(efg n (totalEdgeWeight (graph A) (weights w)) : ℝ) := by
  obtain ⟨checked,rfl⟩ := cuts_eq A H w accepted
  let Y := RationalZeroBypassEdgeFamily.cuts H w
  let α := (efg n (totalEdgeWeight (graph A) (weights w)) : ℝ)
  have reduced := RationalZeroBypassEdgeFamily.cuts_spec H w
  refine ⟨fun _ member => ?_,fun e => ?_⟩
  · obtain ⟨X,seen,rfl⟩ := List.mem_map.mp member
    exact liftCut_good A H w X checked (reduced.1 X seen)
  · by_cases actual : e ∈ graphEdges (graph A)
    · have bound (f : Edge n) : (Y.countP (fun X => decide (f ∈ X)) : ℝ) / Y.length ≤
          (8*α)*(weights w f : ℝ) := by
        have factors : (efg n (totalEdgeWeight (graph H) (weights w)) : ℝ) ≤ α :=
          Nat.cast_le.mpr (universal_le A H w checked)
        refine (reduced.2 f).trans ?_
        calc
          _ ≤ 8*(weights w f : ℝ)*α := by
            gcongr
            exact weight_le H w f
          _ = _ := by ring
      have lift := liftCuts_marginal A H w Y checked (α := 8*α) (by positivity) bound e
      change ((_ : Nat) : ℝ) / ((Y.map (liftCut A H w)).length : ℝ) ≤ _
      rw [List.length_map]
      refine lift.trans ?_
      have same := congrArg (fun q : ℝ≥0 => (q : ℝ)) (originalWeight_eq A w e)
      rw [actualEdgeWeight_of_adj _ _ ((mem_graphEdges _ _).mp actual)] at same
      rw [← same]
      change _ ≤ 8*(originalWeight A w e : ℝ)*α
      ring_nf
      rfl
    · have count : (Y.map (liftCut A H w)).countP (fun X => decide (e ∈ X)) = 0 := by
        apply Nat.eq_zero_of_not_pos
        rintro positive
        obtain ⟨X,inList,hit⟩ := List.countP_pos_iff.mp positive
        obtain ⟨Z,_,rfl⟩ := List.mem_map.mp inList
        exact actual ((mem_liftCut A H w Z e).mp (of_decide_eq_true hit)).1
      rw [count,Nat.cast_zero,zero_div]
      positivity

theorem cuts_length_le (A H : Adjacency n) (w : Weights n) {L : List (Finset (Edge n))}
    (accepted : cuts A H w = some L) :
    let R := RationalPaidCorridorEdgeFamily.residual (RationalZeroClasses.pruneBypass H w) w
    let k := RationalPositiveArcEdgeFamily.count (RationalCorridorEdgeFamily.restricted R w) w
    let α := efg n (totalEdgeWeight (graph A) (weights w))
    L.length ≤ RationalOriginalEdgeFamily.horizon A w (α : ℚ≥0) k := by
  obtain ⟨checked,rfl⟩ := cuts_eq A H w accepted
  simp only [List.length_map]
  have mass : originalTotal H w ≤ originalTotal A w := by
    apply (NNRat.cast_le (K := ℝ≥0)).mp
    rw [RationalGuardedLargeBudgetEdgeFamily.originalTotal_cast,
      RationalGuardedLargeBudgetEdgeFamily.originalTotal_cast]
    exact total_le A H w checked
  have factor : (efg n (totalEdgeWeight (graph H) (weights w)) : ℚ≥0) ≤
      (efg n (totalEdgeWeight (graph A) (weights w)) : ℚ≥0) :=
    Nat.cast_le.mpr (universal_le A H w checked)
  refine (RationalZeroBypassEdgeFamily.cuts_length_le H w).trans ?_
  unfold RationalOriginalEdgeFamily.horizon RationalWeakFamily.edgeRounds RationalWeakFamily.edgeMagnitude
  apply Nat.add_le_add_right
  apply Nat.mul_le_mul_left
  apply Nat.size_le_size
  apply Nat.ceil_mono
  gcongr

theorem cuts_nonempty (A H : Adjacency n) (w : Weights n) {L : List (Finset (Edge n))}
    (accepted : cuts A H w = some L) : 0 < L.length := by
  obtain ⟨_,rfl⟩ := cuts_eq A H w accepted
  rw [List.length_map]
  exact RationalPaidCorridorEdgeFamily.cuts_nonempty (RationalZeroClasses.pruneBypass H w) w

/-- A failed subgraph check declines before reading any tape. -/
def draw (A H : Adjacency n) (w : Weights n) (trials : Nat) (tape : List Bool) :
    Option ((Option (Finset (Edge n)) × Nat) × EncodedSolverBits.Tape) :=
  (cuts A H w).bind fun L => EncodedSolverBits.run (BinaryFamilySampler.choose L trials) tape

theorem draw_used (A H : Adjacency n) (w : Weights n) (trials : Nat) (tape : List Bool)
    {L : List (Finset (Edge n))} (accepted : cuts A H w = some L)
    (enough : trials*FairBitWords.width L.length ≤ tape.length) :
    ∃ X paid used, draw A H w trials tape = some ((X,paid),(tape.drop used,used)) ∧
      used ≤ trials*FairBitWords.width L.length := by
  simpa only [draw,accepted,Option.bind_some] using BinaryFamilySampler.choose_used L trials tape enough

theorem draw_valid (A H : Adjacency n) (w : Weights n) {trials : Nat} {tape rest : List Bool}
    {X : Finset (Edge n)} {paid used : Nat}
    (played : draw A H w trials tape = some ((some X,paid),(rest,used))) : Good A w X := by
  obtain ⟨L,accepted,run⟩ := Option.bind_eq_some_iff.mp played
  have hit := EncodedSolverBits.run_support (BinaryFamilySampler.choose_binary L trials) run
  exact (cuts_spec A H w accepted).1 X ((BinaryFamilySampler.choose_supported L trials hit).1 X (by simp))

theorem draw_law (A H : Adjacency n) (w : Weights n) (trials : Nat)
    {L : List (Finset (Edge n))} (accepted : cuts A H w = some L) :
    let q := trials*FairBitWords.width L.length
    let p := (EncodedSolverBits.fairTape q).map (fun tape => ((draw A H w trials tape).map (fun r => r.1.1)).join)
    p none = BoundedBitRejection.law L.length trials none ∧
      ∀ e, FiniteAmplification.probability p (fun o => ∃ X ∈ o, e ∈ X) ≤
        8*(originalWeight A w e : ℝ)*(efg n (totalEdgeWeight (graph A) (weights w)) : ℝ) := by
  let q := trials*FairBitWords.width L.length
  let p := (EncodedSolverBits.fairTape q).map (fun tape => ((draw A H w trials tape).map (fun r => r.1.1)).join)
  change p none = _ ∧ ∀ e, FiniteAmplification.probability p (fun o => ∃ X ∈ o, e ∈ X) ≤ _
  have exactLaw : p = (FiniteDrawTrees.ideal (BinaryFamilySampler.choose L trials)).map Prod.fst := by
    have runLaw := congrArg (PMF.map (fun o : Option (Option (Finset (Edge n)) × Nat) => (o.map Prod.fst).join))
      (EncodedSolverBits.run_fairTape (BinaryFamilySampler.choose_within L trials)
        (BinaryFamilySampler.choose_binary L trials))
    simpa only [p,q,PMF.map_comp,Function.comp_def,Option.map_map,Option.map_some,Option.join_some,
      draw,accepted,Option.bind_some] using runLaw
  rw [exactLaw]
  have nonempty := cuts_nonempty A H w accepted
  refine ⟨BinaryFamilySampler.choose_failure L nonempty trials,fun e => ?_⟩
  rw [BinaryFamilySampler.choose_marginal L nonempty trials (fun X => e ∈ X)]
  have nonnegative : (0 : ℝ) ≤ (L.countP (fun X => decide (e ∈ X)) : ℝ) / L.length := by positivity
  exact (mul_le_of_le_one_left nonnegative (sub_le_self _ ENNReal.toReal_nonneg)).trans
    ((cuts_spec A H w accepted).2 e)

end DirectedFlowCutGap.RationalCheckedReplacementFamily
