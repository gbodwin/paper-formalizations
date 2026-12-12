import DirectedFlowCutGap.DiscountDistanceHeight

/-! A flat test followed by an automatic search over admissible
distance potentials. Only after the flat test fails do we need
the original demand list and the shared auxiliary distance table. -/
namespace DirectedFlowCutGap.AutomaticDistanceDiscount

open scoped NNReal NNRat
open BinaryFractionalWalkOracle (Adjacency graph)
open RationalEdgeThresholds (Weights weights)
open RationalExactEdgeOracle (arcSet_value)
open RationalEdgeDecomposition (originalTotal)
open RationalClippedThresholdDistance (rows read)
open RationalPotentialDiscount (matrix accept accepted)
open VertexDiscountFamily (Family)
open DiscountAuxiliaryGraph (complete costs)
open DiscountDistanceHeight (height)

variable {n : ℕ}

def demands (A : Adjacency n) (w : Weights n) :=
  RationalClippedThresholdDistance.thresholdDemands A w

def fits (A : Adjacency n) (w : Weights n) (h : Fin n → ℚ≥0) : Bool :=
  decide (originalTotal A (matrix h w) ≤ originalTotal A w)

theorem admissible (A : Adjacency n) (w : Weights n) (root : Fin n) :
    let h := height A (demands A w) root
    accept A w h = fits A w h := by
  let D := demands A w
  let h := height A D root
  have steps : RationalPotentialDiscount.steps A h = true := by
    rw [RationalPotentialDiscount.steps,decide_eq_true_eq,arcSet_value]
    exact DiscountDistanceHeight.steps A D root
  have ordered : RationalPotentialDiscount.ordered A w h = true := by
    rw [RationalPotentialDiscount.ordered,List.all_eq_true]
    exact fun e he => decide_eq_true (DiscountDistanceHeight.ordered A D root e he)
  change accept A w h = _
  rw [accept,steps,ordered]
  rfl

def search (A : Adjacency n) (w : Weights n) : Option (Fin n) :=
  let base := originalTotal A w
  let D := demands A w
  let table := rows (complete n) (costs A D)
  (List.finRange n).find? fun root =>
    decide (originalTotal A (matrix (read table root) w) ≤ base)

theorem search_eq (A : Adjacency n) (w : Weights n) : search A w =
    (List.finRange n).find? (fun i => fits A w (height A (demands A w) i)) := rfl

theorem found {A : Adjacency n} {w : Weights n} {i : Fin n} (hit : search A w = some i) :
    accept A w (height A (demands A w) i) = true := by
  rw [search_eq] at hit
  rw [admissible]
  exact List.find?_some (p := fun j => fits A w (height A (demands A w) j)) hit

theorem search_iff (A : Adjacency n) (w : Weights n) :
    (search A w).isSome = true ↔ ∃ i : Fin n, accept A w (height A (demands A w) i) = true := by
  rw [search_eq,List.find?_isSome]
  simp only [List.mem_finRange,true_and,admissible]

inductive Source (n : ℕ)
  | flat
  | rooted (root : Fin n)
deriving DecidableEq

def choose (A : Adjacency n) (w : Weights n) : Option (Source n) :=
  if RationalVertexDiscount.accept A w then some .flat else (search A w).map Source.rooted

theorem choose_iff (A : Adjacency n) (w : Weights n) :
    (choose A w).isSome = true ↔ RationalVertexDiscount.accept A w = true ∨
      ∃ i : Fin n, accept A w (height A (demands A w) i) = true := by
  rw [← search_iff]
  unfold choose
  split <;> simp_all

theorem choose_sound (pos : 0 < n) (A : Adjacency n) (w : Weights n)
    (ok : (choose A w).isSome = true) : Family (graph A) (weights w) := by
  rcases (choose_iff A w).mp ok with cheap | ⟨i,hit⟩
  · exact RationalVertexDiscount.accepted pos A w cheap
  · exact accepted pos A w _ hit

end DirectedFlowCutGap.AutomaticDistanceDiscount
