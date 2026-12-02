import DirectedFlowCutGap.LabelledSurplusDraw

/-! Every arc used by a restricted path has a tail in the designated label
class. Injectivity gives a bound using this class instead of ambient n. -/
namespace DirectedFlowCutGap.LabelledLocalSpan

open scoped NNRat NNReal
open BinaryFractionalWalkOracle (Adjacency graph)
open RationalEdgeThresholds (Weights weights)
open RationalEdgeDecomposition (Good originalTotal originalWeight)
open ExactFlowCutGap (efg)
open RefinedSurplusBlocks (restrict)
open LabelledSurplusDraw (block)

def members {n k : Nat} (label : Fin n → Fin k) (owner : Fin k) : Finset (Fin n) :=
  Finset.univ.filter fun v => label v = owner

theorem path_span {n k : Nat} (A : Adjacency n) (label : Fin n → Fin k) (owner : Fin k)
    {s t : Fin n} (p : SimplePath (graph (restrict A (block A label owner))) s t) :
    p.edgeLength ≤ (members label owner).card := by
  let locate (i : Fin p.edgeLength) : ↥(members label owner) := ⟨p.vertex i.castSucc, by
    have adj := p.adjacent i
    change (restrict A (block A label owner))[(p.vertex i.castSucc).val][(p.vertex i.succ).val] = true at adj
    have edge : A[(p.vertex i.castSucc).val][(p.vertex i.succ).val] = true ∧
        (p.vertex i.castSucc,p.vertex i.succ) ∈ block A label owner := by
      simpa only [restrict,Vector.getElem_ofFn,Bool.and_eq_true,decide_eq_true_eq] using adj
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp edge.2).2⟩⟩
  have distinct : Function.Injective locate := by
    intro i j same
    have vertices : p.vertex i.castSucc = p.vertex j.castSucc := congrArg Subtype.val same
    have sameValue := congrArg (fun v : Fin (p.edgeLength+1) => v.val) (p.injective vertices)
    exact Fin.ext sameValue
  simpa only [Fintype.card_fin,Fintype.card_coe] using Fintype.card_le_of_injective locate distinct

theorem block_cuts {n k : Nat} (A : Adjacency n) (w : Weights n)
    (label : Fin n → Fin k) (owner : Fin k) (ceiling : ℚ≥0)
    (accepted : SurplusExcess.admittedWithin (restrict A (block A label owner)) w
      (members label owner).card ceiling) :
    let B := restrict A (block A label owner)
    let L := NormalizedSurplusQuota.cuts B w
    0 < L.length ∧ L.length ≤ 2*n ∧ (∀ X ∈ L, Good B w X) ∧
      ∀ e, (L.countP (fun X => decide (e ∈ X)) : ℝ) / (L.length : ℝ) ≤
        4 * (originalWeight B w e : ℝ) * (efg n (totalEdgeWeight (graph B) (weights w)) : ℝ) :=
  SurplusExcess.cuts_spec_within _ w ceiling accepted (fun p _ => path_span A label owner p)

end DirectedFlowCutGap.LabelledLocalSpan
