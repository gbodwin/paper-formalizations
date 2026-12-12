import DirectedFlowCutGap.FactorFreeRecurrence

/-! A single deterministic priced-cut run for every positive integral
rounding bound. The empty-cut test also handles zero factors. -/
namespace DirectedFlowCutGap.FactorFreeFloorFamily

open scoped NNReal NNRat BigOperators
open BinaryFractionalWalkOracle (Adjacency graph)
open RationalEdgeThresholds (Weights weights demands_iff)
open RationalEdgeDecomposition (originalWeight originalWeight_eq originalTotal Good)
open RationalExactEdgeOracle (Edge checkDemandCut checkDemandCut_original_iff)
open RationalWeakFamily (edgeRounds edgeRounds_pos)
open RationalClippedThresholdDistance (thresholdDemands_eq)
open SupportPriceOracle (banned oracle oracle_value zero_good)
open FactorFreeRecurrence (play play_spec play_length)

variable {n : ℕ}

def family (A : Adjacency n) (q : Weights n) (N : ℕ) (W : ℚ≥0) : List (Finset (Edge n)) :=
  let D := RationalClippedThresholdDistance.thresholdDemands A q
  if checkDemandCut A D ∅ then [∅] else
    (play (originalWeight A q) N W (oracle A D (banned A q))).cuts

theorem length (A : Adjacency n) (q : Weights n) (N : ℕ) (W : ℚ≥0) :
    let L := family A q N W
    0 < L.length ∧ L.length ≤ edgeRounds N W := by
  have pos := edgeRounds_pos N W
  unfold family
  dsimp only
  split
  · exact ⟨Nat.zero_lt_one,pos⟩
  · rw [play_length]
    exact ⟨pos,le_rfl⟩

theorem real_cost (A : Adjacency n) (q : Weights n) (a : ℚ≥0)
    (valid : HasEdgeRoundingFactor (graph A) (weights q) (a : ℝ))
    (c : Edge n → ℝ) (nonnegative : ∀ e, 0 ≤ c e) :
    ∃ X : Finset (Edge n), Good A q X ∧ (∑ e ∈ X,c e) ≤ (a : ℝ) *
      mwPotential (fun e => (originalWeight A q e : ℝ)) c := by
  obtain ⟨X,⟨arcs,cuts⟩,price⟩ := valid.real_cost_round c nonnegative
  refine ⟨X,⟨arcs,fun s t demand => cuts s t ((demands_iff A q (s,t)).mp demand)⟩,?_⟩
  have same (e : Edge n) : (originalWeight A q e : ℝ) =
      (actualEdgeWeight (graph A) (weights q) e : ℝ) :=
    congrArg (fun x : ℝ≥0 => (x : ℝ)) (originalWeight_eq A q e)
  simpa only [same] using price

theorem family_spec (A : Adjacency n) (q : Weights n) {N a : ℕ} (W : ℚ≥0)
    (pos : 0 < N) (card : n ≤ N) (mass : originalTotal A q ≤ 2*W)
    (floor : ∀ e, 0 < originalWeight A q e → (N : ℚ≥0)⁻¹ ≤ originalWeight A q e)
    (valid : HasEdgeRoundingFactor (graph A) (weights q) (a : ℝ)) :
    let L := family A q N W
    (∀ X ∈ L, Good A q X ∧ ∀ e ∈ X, 0 < originalWeight A q e) ∧
    ∀ e, (L.countP (fun X => decide (e ∈ X)) : ℝ)/(L.length : ℝ) ≤
      4*(originalWeight A q e : ℝ)*(a : ℝ) := by
  unfold family
  dsimp only
  split
  · rename_i ok
    rw [thresholdDemands_eq,checkDemandCut_original_iff] at ok
    refine ⟨by simpa using ok,fun e => ?_⟩
    simp
    positivity
  · rename_i no
    have ha : 1 ≤ (a : ℚ≥0) := by
      have h : a ≠ 0 := by
        rintro rfl
        rw [Nat.cast_zero] at valid
        rw [thresholdDemands_eq,checkDemandCut_original_iff] at no
        exact no (zero_good A q valid)
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr h
    have typed : HasEdgeRoundingFactor (graph A) (weights q) ((a : ℚ≥0) : ℝ) := by
      simpa only [NNRat.cast_natCast] using valid
    have size : Fintype.card (Edge n) ≤ N*N := by
      simpa only [Edge,Fintype.card_prod,Fintype.card_fin] using Nat.mul_le_mul card card
    have result := play_spec (originalWeight A q) pos W a size mass floor ha (Good A q)
      (RationalExactEdgeOracle.run A q) _ (oracle_value A q _ typed)
      (fun c => RationalExactEdgeOracle.run_spec A q c _ typed) (real_cost A q _ typed)
    simpa only [NNRat.cast_natCast] using result

end DirectedFlowCutGap.FactorFreeFloorFamily
