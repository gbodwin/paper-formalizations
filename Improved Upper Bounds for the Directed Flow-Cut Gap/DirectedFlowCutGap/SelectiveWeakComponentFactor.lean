import DirectedFlowCutGap.WeakComponentExactFactor

/-! Use the endpoint-cap proof on small weak components and exact search
only on the remaining components. One reached original empty-cut query
resolves the zero-versus-one distinction across all small components. -/
namespace DirectedFlowCutGap.SelectiveWeakComponentFactor

open BinaryFractionalWalkOracle (Adjacency graph)
open RationalEdgeThresholds (Weights weights demands_iff)
open RationalInstanceEdgeFactor (emptyCutAccepted emptyCutAccepted_iff emptyCutAccepted_zero endpointCap
  least leastSupported leastSupported_eq least_le_one_of_endpointCap_le_two)

private def restrict {n : ℕ} (A : Adjacency n) (label : Fin n → Fin n) (b : Fin n) : Adjacency n :=
  Vector.ofFn fun u => Vector.ofFn fun v => A[u.val][v.val] && decide (label u = b)

private def labels {n : ℕ} (A : Adjacency n) : Fin n → Fin n :=
  fun u => (AutomaticWeakLabels.derive A).1[u.val]

private def represented {n : ℕ} (label : Fin n → Fin n) : Finset (Fin n) :=
  Finset.univ.image label

private def wide {n : ℕ} (A : Adjacency n) (w : Weights n) (label : Fin n → Fin n) : Finset (Fin n) :=
  (represented label).filter fun b => 2 < endpointCap (restrict A label b) w

private def originalEmpty {n : ℕ} (A : Adjacency n) (w : Weights n) : Bool :=
  (StoredCorridorClosure.check A (ChargedEdgeThresholdDemands.demands A w).1 ∅).1

private theorem originalEmpty_eq {n : ℕ} (A : Adjacency n) (w : Weights n) :
    originalEmpty A w = emptyCutAccepted A w := by
  apply Bool.eq_iff_iff.mpr
  rw [originalEmpty,ChargedEdgeThresholdDemands.demands_value,StoredCorridorClosure.check_value,
    RationalExactEdgeOracle.corridorFeasible_iff,emptyCutAccepted_iff]
  have demandSet : {e | e ∈ RationalEdgeThresholds.demands A w} = edgeThresholdDemands (graph A) (weights w) := by
    ext e
    exact demands_iff A w e
  rw [demandSet]

structure Result where
  factor : ℕ
  searchedBlocks : ℕ
  globalEmptyQuery : Bool

private def evaluateWithLabels {n : ℕ} (A : Adjacency n) (w : Weights n) (label : Fin n → Fin n) : Result :=
  let expensive := wide A w label
  let bound := expensive.sup fun b => leastSupported (restrict A label b) w
  if bound = 0 then
    ⟨if originalEmpty A w then 0 else 1,expensive.card,true⟩
  else
    ⟨bound,expensive.card,false⟩

/-- Small components supply an upper bound of one. A positive maximum on
the remaining components already dominates those bounds. -/
def evaluate {n : ℕ} (A : Adjacency n) (w : Weights n) : Result :=
  let retainedLabels := (AutomaticWeakLabels.derive A).1
  evaluateWithLabels A w (fun u : Fin n => retainedLabels[u.val])

private theorem evaluate_eq {n : ℕ} (A : Adjacency n) (w : Weights n) :
    evaluate A w = evaluateWithLabels A w (labels A) := rfl

theorem evaluate_factor {n : ℕ} (A : Adjacency n) (w : Weights n) : (evaluate A w).factor = least A w := by
  let label := labels A
  let reps := represented label
  let expensive := wide A w label
  let calculate b := leastSupported (restrict A label b) w
  let upper := expensive.sup calculate
  have component : reps.sup calculate = least A w := by
    rw [← leastSupported_eq,← WeakComponentExactFactor.leastByComponent_eq]
    rfl
  have lower : upper ≤ least A w := by
    rw [← component]
    exact Finset.sup_mono (Finset.filter_subset _ _)
  have dominates (k : ℕ) (positive : 1 ≤ k) (bound : upper ≤ k) :
      least A w ≤ k := by
    rw [← component]
    apply Finset.sup_le
    intro b member
    by_cases cap : endpointCap (restrict A label b) w ≤ 2
    · change leastSupported (restrict A label b) w ≤ k
      rw [leastSupported_eq]
      exact (least_le_one_of_endpointCap_le_two _ _ cap).trans positive
    · have chosen : b ∈ expensive := Finset.mem_filter.mpr ⟨member,lt_of_not_ge cap⟩
      exact (Finset.le_sup (f := calculate) chosen).trans bound
  have outcome : (evaluate A w).factor = if upper = 0 then (if originalEmpty A w then 0 else 1) else upper := by
    rw [evaluate_eq]
    unfold evaluateWithLabels
    dsimp only [upper,expensive,calculate,label]
    split <;> rfl
  rw [outcome]
  by_cases absent : upper = 0
  · rw [ite_eq_left absent,originalEmpty_eq]
    by_cases empty : emptyCutAccepted A w = true
    · rw [ite_eq_left empty]
      exact ((emptyCutAccepted_zero A w).mp empty).symm
    · rw [ite_eq_right empty]
      have atLeastOne : 1 ≤ least A w :=
        Nat.one_le_iff_ne_zero.mpr fun zero => empty ((emptyCutAccepted_zero A w).mpr zero)
      exact le_antisymm atLeastOne (dominates 1 le_rfl (by simp [absent]))
  · rw [ite_eq_right absent]
    exact le_antisymm lower (dominates upper (Nat.one_le_iff_ne_zero.mpr absent) le_rfl)

theorem evaluate_searchedBlocks {n : ℕ} (A : Adjacency n) (w : Weights n) :
    (evaluate A w).searchedBlocks =
      ((Finset.univ.image (labels A)).filter fun b => 2 < endpointCap (restrict A (labels A) b) w).card := by
  rw [evaluate_eq]
  unfold evaluateWithLabels
  dsimp only
  split <;> rfl

theorem evaluate_emptyQuery {n : ℕ} (A : Adjacency n) (w : Weights n) :
    (evaluate A w).globalEmptyQuery = true ↔
      ∀ b ∈ wide A w (labels A), leastSupported (restrict A (labels A) b) w = 0 := by
  rw [evaluate_eq]
  unfold evaluateWithLabels
  dsimp only
  split
  · rename_i zero
    refine ⟨fun _ b member => ?_,fun _ => rfl⟩
    have bound := Finset.le_sup (f := fun b => leastSupported (restrict A (labels A) b) w) member
    rw [zero] at bound
    exact Nat.le_zero.mp bound
  · rename_i nonzero
    refine ⟨by simp,fun all => ?_⟩
    apply (nonzero (Nat.le_zero.mp ?_)).elim
    exact Finset.sup_le fun b member => Nat.le_of_eq (all b member)

end DirectedFlowCutGap.SelectiveWeakComponentFactor
