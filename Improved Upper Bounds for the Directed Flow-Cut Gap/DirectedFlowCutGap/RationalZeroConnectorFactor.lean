import DirectedFlowCutGap.ZeroConnectorConflicts
import DirectedFlowCutGap.ConflictParity
import DirectedFlowCutGap.ClosedShortcutMatrix
import DirectedFlowCutGap.WeakDecomposition
import DirectedFlowCutGap.EncodedSolverBits

/-! Check the guarded zero-and-half-weight class against the original
demands and run the existing finite conflict parity solver once. -/
namespace DirectedFlowCutGap.RationalZeroConnectorFactor

open scoped NNReal NNRat
open BinaryFractionalWalkOracle (Adjacency graph)
open RationalEdgeThresholds (Weights weights demands demands_iff)
open RationalEdgeDecomposition (weightQ)
open RationalExactEdgeOracle (Edge arcSet arcSet_value)
open RationalInstanceEdgeFactor (least least_valid least_le_of_factor emptyCutAccepted_iff emptyCutAccepted_zero)

private theorem cast_weight {n : ℕ} (w : Weights n) (e : Edge n) :
    (weightQ w e : ℝ≥0) = weights w e := rfl

private theorem cast_half : ((1 / 2 : ℚ≥0) : ℝ≥0) = 1 / 2 := by
  norm_num [NNRat.cast_div]

private def zeroInput {n : ℕ} (A : Adjacency n) (w : Weights n) : EncodedShortcutReachability.Input n where
  adjacency := Vector.ofFn fun s => Vector.ofFn fun t =>
    A[s.val][t.val] && decide (weightQ w (s,t) = 0)
  removed := Vector.replicate n true

private theorem zero_graph {n : ℕ} (A : Adjacency n) (w : Weights n) :
    (zeroInput A w).graph = ZeroConnectorConflicts.zeroGraph (graph A) (weights w) := by
  ext s t
  change (zeroInput A w).adjacency[s.val][t.val] = true ↔
    (graph A).Adj s t ∧ weights w (s,t) = 0
  simp only [zeroInput,Vector.getElem_ofFn,Bool.and_eq_true,decide_eq_true_eq]
  change A[s.val][t.val] = true ∧ weightQ w (s,t) = 0 ↔
    A[s.val][t.val] = true ∧ weights w (s,t) = 0
  rw [← cast_weight,← NNRat.cast_zero (α := ℝ≥0),NNRat.cast_inj]

private def reachable {n : ℕ} (Z : Adjacency n) (s t : Fin n) : Bool :=
  decide (s = t) || Z[s.val][t.val]

private theorem reachable_iff {n : ℕ} (A : Adjacency n) (w : Weights n) (s t : Fin n) :
    reachable (ClosedShortcutMatrix.run (zeroInput A w)).1 s t = true ↔
      Nonempty (DirectedWalk (ZeroConnectorConflicts.zeroGraph (graph A) (weights w)) s t) := by
  rw [← zero_graph]
  let D := zeroInput A w
  by_cases same : s = t
  · subst t
    simp only [reachable,decide_true,Bool.true_or,true_iff]
    exact ⟨.refl _⟩
  · have all : D.removedSet = Finset.univ := by
      ext u
      simp only [D,EncodedShortcutReachability.Input.mem_removedSet,zeroInput,
        Vector.getElem_replicate,Finset.mem_univ]
    have full : ShortcutReachability.restricted D.graph D.removedSet s t = D.graph := by
      ext x y
      simp [ShortcutReachability.restricted,all]
    simp only [reachable,same,decide_false,Bool.false_or,ClosedShortcutMatrix.run_cell,
      EncodedShortcutReachability.Input.materialize_cell,EncodedShortcutReachability.Input.shortcut_true]
    change (s ≠ t ∧ Nonempty (SimplePath (ShortcutReachability.restricted D.graph D.removedSet s t) s t)) ↔ _
    rw [full]
    exact (and_iff_right same).trans nonempty_simplePath_iff_directedWalk

private def halfSet {n : ℕ} (A : Adjacency n) (w : Weights n) : Finset (Edge n) :=
  (arcSet A).filter fun e => weightQ w e = 1 / 2

private theorem halfSet_eq {n : ℕ} (A : Adjacency n) (w : Weights n) :
    halfSet A w = ZeroConnectorConflicts.halfArcs (graph A) (weights w) := by
  ext e
  rw [halfSet,Finset.mem_filter,arcSet_value,mem_graphEdges,ZeroConnectorConflicts.mem_halfArcs,
    ← cast_weight,← cast_half,NNRat.cast_inj]

private def conflictPairs {n : ℕ} (A : Adjacency n) (w : Weights n) : Finset (Edge n × Edge n) :=
  let Z := (ClosedShortcutMatrix.run (zeroInput A w)).1
  let H := halfSet A w
  (H ×ˢ H).filter fun p => reachable Z p.1.2 p.2.1 = true

private theorem conflictPairs_eq {n : ℕ} (A : Adjacency n) (w : Weights n) :
    conflictPairs A w = ZeroConnectorConflicts.pairs (graph A) (weights w) := by
  ext p
  simp [conflictPairs,Finset.mem_product,halfSet_eq,reachable_iff,
    ZeroConnectorConflicts.mem_pairs,and_assoc]

private def numbered {n : ℕ} (P : Finset (Edge n × Edge n)) : Finset (ConflictParity.Pair (n*n)) :=
  P.image fun p => (finProdFinEquiv p.1,finProdFinEquiv p.2)

private theorem colored_iff_split {n : ℕ} (H : Finset (Edge n)) (P : Finset (Edge n × Edge n))
    (inside : ∀ p ∈ P, p.1 ∈ H ∧ p.2 ∈ H) :
    ConflictParity.accepts (numbered P) = true ↔
      ∃ X ⊆ H, ∀ p ∈ P, p.1 ∈ X ↔ p.2 ∉ X := by
  rw [ConflictParity.accepts_iff]
  constructor
  · rintro ⟨colors,proper⟩
    refine ⟨H.filter (fun e => colors (finProdFinEquiv e) = 1),Finset.filter_subset _ _,?_⟩
    intro p member
    have different := proper _ (Finset.mem_image_of_mem _ member)
    obtain ⟨first,second⟩ := inside p member
    simp only [Finset.mem_filter,first,second,true_and]
    simp only [Fin.ext_iff] at different ⊢
    omega
  · rintro ⟨X,_,split⟩
    let colors : Fin (n*n) → Fin 2 := fun i => if finProdFinEquiv.symm i ∈ X then 1 else 0
    refine ⟨colors,?_⟩
    intro p member
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp member
    simp only [colors,finProdFinEquiv.symm_apply_apply]
    by_cases first : q.1 ∈ X
    · simp [first,(split q hq).mp first]
    · have second : q.2 ∈ X := by by_contra absent; exact first ((split q hq).mpr absent)
      simp [first,second]

private def checkedPairs {n : ℕ} (A : Adjacency n) (w : Weights n) : Option (Finset (Edge n × Edge n)) :=
  if ∀ e ∈ arcSet A, weightQ w e = 0 ∨ weightQ w e = 1 / 2 then
    let P := conflictPairs A w
    let D := (demands A w).toFinset
    if ∀ p ∈ P, (p.1.1,p.2.2) ∈ D then some P else none
  else none

private theorem checkedPairs_spec {n : ℕ} (A : Adjacency n) (w : Weights n) {P : Finset (Edge n × Edge n)}
    (accepted : checkedPairs A w = some P) :
    (∀ e ∈ graphEdges (graph A), weights w e = 0 ∨ weights w e = 1/2) ∧
    (∀ p ∈ ZeroConnectorConflicts.pairs (graph A) (weights w),
      (p.1.1,p.2.2) ∈ edgeThresholdDemands (graph A) (weights w)) ∧
    P = ZeroConnectorConflicts.pairs (graph A) (weights w) := by
  unfold checkedPairs at accepted
  split at accepted
  · rename_i rawBinary
    dsimp only at accepted
    split at accepted
    · rename_i guard
      cases accepted
      refine ⟨?_,?_,conflictPairs_eq A w⟩
      · intro e actual
        rw [← cast_weight]
        rcases rawBinary e (by rwa [arcSet_value]) with zero | half
        · simp [zero]
        · exact Or.inr (by rw [half,cast_half])
      · intro p present
        apply (demands_iff A w _).mp
        apply List.mem_toFinset.mp
        exact guard p (by rwa [conflictPairs_eq])
    · contradiction
  · contradiction

private def decision {n : ℕ} (P : Finset (Edge n × Edge n)) : ℕ :=
  if P = ∅ then 0 else if ConflictParity.accepts (numbered P) then 1 else 2

/-- Return the exact factor 0, 1 or 2 when both guards pass. The demand
guard uses one original demand list and the parity test uses the retained pairs. -/
def evaluate {n : ℕ} (A : Adjacency n) (w : Weights n) : Option ℕ :=
  (checkedPairs A w).map decision

theorem evaluate_spec {n : ℕ} (A : Adjacency n) (w : Weights n) {k : ℕ}
    (accepted : evaluate A w = some k) : least A w = k := by
  obtain ⟨P,hP,rfl⟩ := Option.map_eq_some_iff.mp accepted
  obtain ⟨binary,correct,pairsValue⟩ := checkedPairs_spec A w hP
  have zero_iff : P = ∅ ↔ least A w = 0 := by
    rw [← emptyCutAccepted_zero,emptyCutAccepted_iff,
      ZeroConnectorConflicts.empty_valid_iff _ _ binary correct,pairsValue]
  unfold decision
  split
  · exact zero_iff.mp (by assumption)
  · rename_i nonempty
    have positive : 1 ≤ least A w :=
      Nat.one_le_iff_ne_zero.mpr fun h => nonempty (zero_iff.mpr h)
    have one_iff : ConflictParity.accepts (numbered P) = true ↔
        HasEdgeRoundingFactor (graph A) (weights w) 1 := by
      rw [colored_iff_split (halfSet A w),halfSet_eq,pairsValue,
        ZeroConnectorConflicts.factor_one_iff_split _ _ binary correct]
      intro p present
      rw [halfSet_eq,pairsValue] at *
      exact ⟨(ZeroConnectorConflicts.mem_pairs.mp present).1,
        (ZeroConnectorConflicts.mem_pairs.mp present).2.1⟩
    split
    · exact le_antisymm (least_le_of_factor A w 1 (by simpa using one_iff.mp (by assumption))) positive
    · rename_i no
      apply le_antisymm (least_le_of_factor A w 2 (by simpa using ZeroConnectorConflicts.factor_two _ _ binary))
      by_contra! smaller
      have one : least A w = 1 := by omega
      have factor := least_valid A w
      rw [one,Nat.cast_one] at factor
      exact no (one_iff.mpr factor)

structure Family (n : ℕ) where
  factor : ℕ
  cut : Fin 2 → Finset (Edge n)

private def fromPairs {n : ℕ} (H : Finset (Edge n)) (P : Finset (Edge n × Edge n)) : Family n :=
  if P = ∅ then ⟨0,fun _ => ∅⟩ else
    match ConflictParity.coloring (numbered P) with
    | some colors => ⟨1,fun i => H.filter (fun e => colors (finProdFinEquiv e) = i)⟩
    | none => ⟨2,fun _ => H⟩

private theorem fromPairs_factor {n : ℕ} (H : Finset (Edge n)) (P : Finset (Edge n × Edge n)) :
    (fromPairs H P).factor = decision P := by
  unfold fromPairs decision
  split
  · rfl
  · cases h : ConflictParity.coloring (numbered P) with
    | none => simp [(ConflictParity.coloring_none_iff _).mp h]
    | some colors =>
      have accepts : ConflictParity.accepts (numbered P) = true :=
        (ConflictParity.accepts_iff _).mpr ⟨colors,ConflictParity.coloring_spec h⟩
      simp [accepts]

/-- A single parity closure returns the family. Each even and odd
cohort is an original-demand cut when the least factor is one.
Factors zero and two have deterministic choices. -/
def prepare {n : ℕ} (A : Adjacency n) (w : Weights n) : Option (Family n) :=
  (checkedPairs A w).map (fromPairs (halfSet A w))

theorem prepare_factor {n : ℕ} (A : Adjacency n) (w : Weights n) {result : Family n}
    (ready : prepare A w = some result) : least A w = result.factor := by
  obtain ⟨P,hP,rfl⟩ := Option.map_eq_some_iff.mp ready
  apply evaluate_spec
  simp [evaluate,hP,fromPairs_factor]

theorem prepare_valid {n : ℕ} (A : Adjacency n) (w : Weights n) {result : Family n}
    (ready : prepare A w = some result) (choice : Fin 2) :
    result.cut choice ⊆ graphEdges (graph A) ∧
      IsIntegralEdgeCut (graph A) (result.cut choice) (edgeThresholdDemands (graph A) (weights w)) := by
  obtain ⟨P,hP,rfl⟩ := Option.map_eq_some_iff.mp ready
  obtain ⟨binary,guard,equal⟩ := checkedPairs_spec A w hP
  have within := ZeroConnectorConflicts.half_subset (graph A) (weights w)
  unfold fromPairs
  split
  · rename_i empty
    exact ⟨Finset.empty_subset _,(ZeroConnectorConflicts.empty_valid_iff _ _ binary guard).mpr (equal ▸ empty)⟩
  · split
    · rename_i colors hcolor
      refine ⟨(Finset.filter_subset _ _).trans (halfSet_eq A w ▸ within),?_⟩
      apply ZeroConnectorConflicts.valid_of_hits _ _ binary
      intro p present
      have proper := ConflictParity.coloring_spec hcolor _ (Finset.mem_image_of_mem _ (equal ▸ present))
      obtain ⟨first,second,_⟩ := ZeroConnectorConflicts.mem_pairs.mp present
      rw [halfSet_eq]
      simp only [Finset.mem_filter,first,second,true_and]
      simp only [Fin.ext_iff] at proper ⊢
      omega
    · refine ⟨halfSet_eq A w ▸ within,?_⟩
      apply ZeroConnectorConflicts.valid_of_hits _ _ binary
      intro p present
      exact Or.inl (halfSet_eq A w ▸ (ZeroConnectorConflicts.mem_pairs.mp present).1)

noncomputable def law {n : ℕ} (family : Family n) : PMF (Finset (Edge n)) :=
  WeakDecomposition.familyLaw (by decide) family.cut

/-- The uniform two-slot law saturates the weight capacity of each half
arc, with zero mass on every inactive arc. -/
theorem prepare_marginal {n : ℕ} (A : Adjacency n) (w : Weights n) {result : Family n}
    (ready : prepare A w = some result) (e : Edge n) :
    ((law result).toOuterMeasure {X | e ∈ X}).toReal =
      (least A w : ℝ) * (RationalEdgeDecomposition.originalWeight A w e : ℝ) := by
  have factor := prepare_factor A w ready
  obtain ⟨P,hP,rfl⟩ := Option.map_eq_some_iff.mp ready
  rw [law,WeakDecomposition.familyLaw_marginal,factor]
  have member : e ∈ halfSet A w ↔ (RationalEdgeDecomposition.originalWeight A w e : ℚ≥0) = 1 / 2 := by
    rw [halfSet_eq,ZeroConnectorConflicts.mem_halfArcs,← NNRat.cast_inj (α := ℝ≥0),
      RationalEdgeDecomposition.originalWeight_eq,cast_half]
    by_cases h : (graph A).Adj e.1 e.2
    · rw [actualEdgeWeight_of_adj _ _ h]
      simp only [h,true_and]
    · rw [actualEdgeWeight_of_not_adj _ _ h]
      norm_num [h]
  have weightZero (absent : e ∉ halfSet A w) :
      RationalEdgeDecomposition.originalWeight A w e = 0 := by
    rw [← NNRat.cast_inj (α := ℝ≥0),RationalEdgeDecomposition.originalWeight_eq,NNRat.cast_zero]
    by_cases actual : (graph A).Adj e.1 e.2
    · rw [actualEdgeWeight_of_adj _ _ actual]
      have binary := (checkedPairs_spec A w hP).1 e ((mem_graphEdges _ _).mpr actual)
      rcases binary with hz | hhalf
      · exact hz
      · exact (absent ((halfSet_eq A w) ▸ ZeroConnectorConflicts.mem_halfArcs.mpr ⟨actual,hhalf⟩)).elim
    · exact actualEdgeWeight_of_not_adj _ _ actual
  unfold fromPairs
  split
  · simp
  · split
    · rename_i colors answer
      by_cases inside : e ∈ halfSet A w
      · have cardinal : (Finset.univ.filter fun i : Fin 2 => colors (finProdFinEquiv e) = i).card = 1 := by
          have singleton : (Finset.univ.filter fun i : Fin 2 => colors (finProdFinEquiv e) = i) =
              {colors (finProdFinEquiv e)} := by
            ext i
            simp [eq_comm]
          rw [singleton,Finset.card_singleton]
        simp only [Finset.mem_filter,inside,true_and]
        rw [cardinal,(member.mp inside)]
        norm_num
      · simp [inside,weightZero inside]
    · by_cases inside : e ∈ halfSet A w
      · simp [inside,member.mp inside]
      · simp [inside,weightZero inside]

/-- Draw from a prepared family with one literal bit and return the unread tail. -/
def draw {n : ℕ} (family : Family n) : List Bool → Option (Finset (Edge n) × List Bool)
  | [] => none
  | b :: rest => some (family.cut (if b then 1 else 0),rest)

theorem draw_valid {n : ℕ} (A : Adjacency n) (w : Weights n) {result : Family n}
    (ready : prepare A w = some result) (bit : Bool) (rest : List Bool) :
    ∃ X ⊆ graphEdges (graph A), IsIntegralEdgeCut (graph A) X (edgeThresholdDemands (graph A) (weights w)) ∧
      draw result (bit :: rest) = some (X,rest) := by
  let index : Fin 2 := if bit then 1 else 0
  exact ⟨result.cut index,(prepare_valid A w ready index).1,(prepare_valid A w ready index).2,rfl⟩

theorem draw_fair {n : ℕ} (family : Family n) :
    ((EncodedSolverBits.fairTape 1).map (fun tape => (draw family tape).map Prod.fst)) =
      (law family).map some := by
  simp only [EncodedSolverBits.fairTape,PMF.pure_map]
  change (((FiniteDrawTrees.uniformDraw 2 (by decide)).map (fun i => [decide (i.val = 1)])).map
    (fun tape => (draw family tape).map Prod.fst)) = ((FiniteDrawTrees.uniformDraw 2 (by decide)).map family.cut).map some
  rw [PMF.map_comp,PMF.map_comp]
  apply congrArg (fun f : Fin 2 → Option (Finset (Edge n)) => (FiniteDrawTrees.uniformDraw 2 (by decide)).map f)
  funext i
  fin_cases i <;> rfl

end DirectedFlowCutGap.RationalZeroConnectorFactor
